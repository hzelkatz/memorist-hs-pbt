module Memorist.Example.List where

import Memorist.Memorist as M
import Memorist.Data.List
import Test.QuickCheck as QC
    ( quickCheck, Property, arbitrary, Gen, sized
    , NonEmptyList(getNonEmpty), InfiniteList (..)
    , chooseInt, vectorOf
    , (.&&.), forAll, noShrinking )

import Prelude hiding (mapM)

{-
    head :: [a] -> a
    head (x:_) = x
-}
headM :: Th (ListT a) -> MemoristM a
headM txs = do
    tick
    xs <- force txs
    case xs of
        ConsT tx _ -> force tx
        _ -> error "empty list"

prop_headCost :: ReprDemandArb a => NonEmptyList a -> Property
prop_headCost xs = fromPure1 headM (getNonEmpty xs) `exactly` \_ _ -> 1 :: Integer

{-
    tail :: [a] -> [a]
    tail (_:xs) = xs
-}
tailM :: Th (ListT a) -> MemoristM (ListT a)
tailM txs = do
    tick
    xs <- force txs
    case xs of
        ConsT _ tys -> force tys
        _ -> error "empty list"

prop_tailCost :: ReprDemandArb a => NonEmptyList a -> Property
prop_tailCost xs = fromPure1 tailM (getNonEmpty xs) `exactly` \_ _ -> 1 :: Integer

{-
    (++) :: [a] -> [a] -> [a]
    (++) []     ys = ys
    (++) (x:xs) ys = x : xs ++ ys
-}
appendM :: Th (ListT a) -> Th (ListT a) -> MemoristM (ListT a)
appendM txs tys = do
    tick
    xs <- force txs
    case xs of
        NilT -> force tys
        ConsT tx txs' -> do
            tzs <- lazy $ appendM txs' tys
            return $ ConsT tx tzs

-- An incorrect attempt (off by 1)
prop_appendBoundAttempt :: ReprDemandArb a => [a] -> [a] -> Property
prop_appendBoundAttempt xs ys =
    (m `upperboundby` \_ _ -> length xs) .&&.
    (m `upperboundby` \_ d -> sizeD 0 d)
    where m = fromPure2 appendM xs ys

qc_appendBoundAttempt :: IO ()
qc_appendBoundAttempt = quickCheck (prop_appendBoundAttempt :: [Int] -> [Int] -> Property)

-- Correctly specified
prop_appendBound :: ReprDemandArb a => [a] -> [a] -> Property
prop_appendBound xs ys =
    (m `upperboundby` \_ _ -> length xs + 1) .&&.
    (m `upperboundby` \_ d -> sizeD 1 d)
    where m = fromPure2 appendM xs ys

qc_appendBound :: IO ()
qc_appendBound = quickCheck (prop_appendBound :: [Int] -> [Int] -> Property)

-- One must be cautious that, even though the Memorist interface is lazy,
-- one might accidentally forces infinite computations in other places,
-- such as when specifying bounds.
-- For instance, this test hangs if one tries to run it:
--
-- qc_appendInfBad :: IO ()
-- qc_appendInfBad = quickCheck (prop_appendBound ([1,2..]::[Int]) ([1,2..]::[Int]))
--
-- but the issue is because the bound is specified with `length` (which is
-- strict in its argument) on the first input list to the appending function.
-- If we consider a looser bound such as the one below, it works perfectly fine.
prop_appendBoundInf :: ReprDemandArb a => InfiniteList a -> InfiniteList a -> Property
prop_appendBoundInf xs ys =
    let xs' = getInfiniteList xs
        ys' = getInfiniteList ys
    in fromPure2 appendM xs' ys' `upperboundby` \_ d -> sizeD 1 d

qc_appendBoundInf :: IO ()
qc_appendBoundInf = quickCheck (prop_appendBoundInf :: InfiniteList Int -> InfiniteList Int -> Property)

-- take
{-
    -- While the Prelude library version is:

    take :: Int -> [a] -> [a]
    take n xs | 0 < n     = unsafeTake n xs
              | otherwise = []

    unsafeTake :: Int -> [a] -> [a]
    unsafeTake !_  []     = []
    unsafeTake 1   (x: _) = [x]
    unsafeTake m   (x:xs) = x : unsafeTake (m - 1) xs

    -- We look at this alternative version for simplicity:

    take n xs =
        if 0 < n then
            case xs of
                []     -> []
                (y:ys) -> y : take (n - 1) ys
        else []
-}
-- For simplicity, we only study the number of times takeM is called during recursion,
-- ignoring the arithmetic operations (the Int subtraction).
-- We also do not go through the full process to translate the operation into
-- the Memorist monad since it is strict in their operands anyway in Haskell.
takeM :: Th Int -> Th (ListT a) -> MemoristM (ListT a)
takeM tn txs = do
    tick
    n <- force tn
    if 0 < n then do
        xs <- force txs
        case xs of
            NilT         -> return NilT
            ConsT ty tys -> do
                tn1 <- lazy $ return $ n - 1
                tzs <- lazy $ takeM tn1 tys
                return $ ConsT ty tzs
    else return NilT

-- Both bounds should hold; the 2nd one is more precise.
-- In the paper we present the first one as a running example before
-- introducing the representation and random generation of demand.

prop_takeBound :: ReprDemandArb a => Int -> [a] -> Property
prop_takeBound n xs = fromPure2 takeM n xs `upperboundby` \_ _ -> 1 + max 0 n

qc_takeBound :: IO ()
qc_takeBound = quickCheck (prop_takeBound :: Int -> [Int] -> Property)

prop_takeBound' :: ReprDemandArb a => Int -> [a] -> Property
prop_takeBound' n xs = fromPure2 takeM n xs `upperboundby` \_ d -> min (1 + max 0 n) (sizeD 1 d)

qc_takeBound' :: IO ()
qc_takeBound' = quickCheck (prop_takeBound' :: Int -> [Int] -> Property)

-- In particular the above bound works for infinite lists as well.
prop_takeBoundInf :: ReprDemandArb a => Int -> InfiniteList a -> Property
prop_takeBoundInf n xs =
    let xs' = getInfiniteList xs in
    fromPure2 takeM n xs' `upperboundby` \_ d -> min (1 + max 0 n) (sizeD 1 d)

qc_takeBoundInf :: IO ()
qc_takeBoundInf = quickCheck (prop_takeBoundInf :: Int -> InfiniteList Int -> Property)

-- This below should also work, but one should be careful due to the use of
-- length in the bound. It works only for finite lists, and it happens that
-- the default generator for lists always produces finite lists.
prop_takeBoundFin :: ReprDemandArb a => Int -> [a] -> Property
prop_takeBoundFin n xs =
    fromPure2 takeM n xs `upperboundby` \_ _ -> min (1 + max 0 n) (length xs + 1)

qc_takeBoundFin :: IO ()
qc_takeBoundFin = quickCheck (prop_takeBoundFin :: Int -> [Int] -> Property)

--------------------------------------------------------------------------------

{-
    reverse :: [a] -> [a]
    reverse l = rev l []
    where
        rev []     a = a
        rev (x:xs) a = rev xs (x:a)
-}
reverseM :: Th (ListT a) -> MemoristM (ListT a)
reverseM tl = tick >> lazy (return NilT) >>= revM tl
-- revM :: Th (ListT a) -> Th (ListT a) -> MemoristM (ListT a)
    where
        revM txs ta = do
            tick
            xs <- force txs
            case xs of
                NilT -> force ta
                ConsT tx txs' -> do
                    ta' <- lazy $ return $ ConsT tx ta
                    revM txs' ta'

-- This implementation iterates over the input list exactly once regardless of
-- the demand on value, and hence the cost specification below.
-- The 'exact' combinator specify that the cost of the program exactly
-- equals to the expression supplied as its last argument.
prop_reverseCost :: ReprDemandArb a => [a] -> Property
prop_reverseCost xs = fromPure1 reverseM xs `exactly` \_ _ -> length xs + 2

qc_reverseCost :: IO ()
qc_reverseCost = quickCheck (prop_reverseCost :: [Int] -> Property)

-- In comparison, this is a naïve implementation of reverse
{-
    reverseNaive :: [a] -> [a]
    reverseNaive []     = []
    reverseNaive (x:xs) = reverseNaive xs ++ [x]
-}
reverseNaiveM :: Th (ListT a) -> MemoristM (ListT a)
reverseNaiveM txs = do
    tick
    xs <- force txs
    case xs of
        NilT -> return NilT
        ConsT tx txs' -> do
            tr <- lazy $ reverseNaiveM txs'
            ty <- lazy $ do
                tn <- lazy $ return NilT
                return $ ConsT tx tn
            appendM tr ty

-- The naïve implementation is known to belong to O(n^2).

-- We try the linear bound first, which should usually be falsified
prop_reverseNaiveCostFail :: ReprDemandArb a => [a] -> Property
prop_reverseNaiveCostFail xs =
    fromPure1 reverseNaiveM xs `upperboundby` \_ _ -> 2 * (length xs + 1)

qc_reverseNaiveCostFail :: IO ()
qc_reverseNaiveCostFail = quickCheck (prop_reverseNaiveCostFail :: [Int] -> Property)

-- Note: tests without shrinking sometimes provide more interesting counterexamples
prop_reverseNaiveCostFail' :: Property
prop_reverseNaiveCostFail' = noShrinking (prop_reverseNaiveCostFail :: [Int] -> Property)

-- This is the upper bound on its computation cost
prop_reverseNaiveUBound :: ReprDemandArb a => [a] -> Property
prop_reverseNaiveUBound xs =
    fromPure1 reverseNaiveM xs `upperboundby` \_ d -> (sizeD 0 d + 1) * (length xs + 1)

qc_reverseNaiveUBound :: IO ()
qc_reverseNaiveUBound = quickCheck (prop_reverseNaiveUBound :: [Int] -> Property)

{-
-- We can compare the cost incurred by the two versions of reverse
-- on the same input (and wrt the same demand on the value).
--
-- NOTE: while this property likely holds, we have to take into account that
-- the Naive version has additional overhead since reverse itself and append both
-- contribute to the final cost. This will inflates the cost of the naive reverse
-- but it is more than what we are actually interested.
-- A better comparison would be to *not* tick in the reverseNaiveM (ie counting
-- only ticks of append), in which case the one below likely still holds.
prop_compareReverse :: ReprDemandArb a => [a] -> QC.Property
prop_compareReverse xs = compareOnSame (fromPure1 reverseM xs) (fromPure1 reverseNaiveM xs) $
    \cost1 cost2 -> cost1 <= cost2 + 2

qcN_compareReverse :: Int -> IO ()
qcN_compareReverse n = quickCheckN n (prop_compareReverse :: [Int] -> QC.Property)
-}

--------------------------------------------------------------------------------

-- Examples involving potentially non-terminating computations

-- repeat
{-
    -- The Prelude library version is defined using tying-the-knot pattern

    repeat x = xs where xs = x : xs

    -- which is not supported yet in the framework.
    -- For the current case study we consider:

    repeat x = x : repeat x
-}
repeatM :: Th a -> MemoristM (ListT a)
repeatM tx = tick >> (return . ConsT tx =<< lazy (repeatM tx))

prop_repeatCost :: ReprDemandArb a => a -> Property
prop_repeatCost x = fromPure1 repeatM x `exactly` \_ d -> sizeD 0 d

-- This should run fine and typically pass all tests.
-- 
-- However, caution is needed.
-- Computation of repeatM itself can go on indefinitely when demanded in full:
-- try running and printing
--      eval (fromPure1 repeatM True) initstate
-- it will keep printing the list.
-- Despite this, it is generally fine to check the above specification of
-- repeatM' directly like the one below. This is because, while the demand is
-- generated based on the value of computing repeatM', both the generator and
-- the computation of the cost inference functions underlying our framework
-- both behave lazily by default.
-- 
-- In principle it may be possible for it to keep generating demand needing the next thunk,
-- i.e. a 'potentially infinite demand', though we have not observed this in practice.
-- Generally speaking, even if it is possible, it should be very unlikely.
qc_repeatCost :: IO ()
qc_repeatCost = quickCheck (prop_repeatCost :: Int -> Property)


-- replicate
{-
    replicate n x  =  take n (repeat x)
-}
replicateM :: Th Int -> Th a -> MemoristM (ListT a)
replicateM tn tx = tick >> (takeM tn =<< lazy (repeatM tx))

-- The specified bound is an intuitive combination of
-- - the single tick intrinsic to replicate itself,
-- - the upperbound on cost due to repeat producing part of lists up to the demand, and
-- - the upperbound on cost due to take taking from (consuming) the produced list.
-- That is, 1 + max 0 n + (1 + max 0 n) = 2 + 2 * max 0 n
prop_replicateBound :: ReprDemand a => Int -> a -> Property
prop_replicateBound n x =
    fromPure2 replicateM n x `exactlyWith` fullDemand $ \_ _ -> 2 + 2 * max 0 n

qc_replicateBound :: IO ()
qc_replicateBound = quickCheck (prop_replicateBound :: Int -> Int -> Property)

-- If we take the demand into account, the cost can be entirely expressed
-- in terms of the number of constructors demanded from the final result
-- (plus 1 for the outermost tick from replicateM itself).
-- Implicitly, this assumes reasonably that we can never demand more elements,
-- i.e. a list of greater length, than can be constructed by replicate.
-- This assumption is guaranteed by our implementation of the demand generator
-- invoked by the `upperboundby` combinator.
prop_replicateBound' :: ReprDemandArb a => Int -> a -> Property
prop_replicateBound' n x =
    fromPure2 replicateM n x `upperboundby` \_ d -> 1 + 2 * sizeD 1 d

qc_replicateBound' :: IO ()
qc_replicateBound' = quickCheck (prop_replicateBound' :: Int -> Int -> Property)

--------------------------------------------------------------------------------

-- Examples involving higher-order functions

{-
    foldr :: (a -> b -> b) -> b -> [a] -> b
    foldr k z [] = z
    foldr k z (x:xs) = let acc = foldr k z xs in x `k` acc
-}
foldrM :: Th (Th a -> Th b -> MemoristM b) -> Th b -> Th (ListT a) -> MemoristM b
foldrM tk tz txs = do
    tick
    xs <- force txs
    case xs of
        NilT -> force tz
        ConsT ty tys -> do
            ta <- lazy $ foldrM tk tz tys
            k <- force tk
            k ty ta

{-
-- foldl classical implementation

    foldl :: (b -> a -> b) -> b -> [a] -> b
    foldl k z [] = z
    foldl k z (x:xs) = let z' = z `k` x in foldl k z' xs
-}
foldlM :: Th (Th b -> Th a -> MemoristM b) -> Th b -> Th (ListT a) -> MemoristM b
foldlM tk tz txs = do
    tick
    xs <- force txs
    case xs of
        NilT -> force tz
        ConsT ty tys -> do
            tz' <- lazy $ do
                k <- force tk
                k tz ty
            foldlM tk tz' tys

{-
    concat :: [[a]] -> [a]
    concat = foldr (++) []
-}
concatM :: Th (ListT (ListT a)) -> MemoristM (ListT a)
concatM txs = do
    tick
    ta <- lazy $ return appendM
    tz <- lazy $ return NilT
    foldrM ta tz txs

cost_concatM :: ReprDemand a => [[a]] -> (Rep [a] -> Dem (Rep [a])) -> Cost
cost_concatM xss = infcost (fromPure1 concatM xss)

prop_concatMBound :: ReprDemandArb a => [[a]] -> Property
prop_concatMBound xss =
    fromPure1 concatM xss `upperboundby` \_ d -> 2 * (sizeD 1 d + length xss) + 1

qc_concatMBound :: IO ()
qc_concatMBound = quickCheck (prop_concatMBound :: [[Int]] -> Property)

-- Alternative specification not in paper
prop_concatMBound' :: ReprDemandArb a => [[a]] -> Property
prop_concatMBound' xss =
    fromPure1 concatM xss `upperboundby` \_ _ -> 2 * length xss + length (concat xss) + 2

concatLM :: Th (ListT (ListT a)) -> MemoristM (ListT a)
concatLM txs = do
    tick
    ta <- lazy $ return appendM
    tz <- lazy $ return NilT
    foldlM ta tz txs

cost_concatLM :: ReprDemand a => [[a]] -> (Rep [a] -> Dem (Rep [a])) -> Cost
cost_concatLM xss = infcost (fromPure1 concatLM xss)

-- This will likely be falsified: the fold version of concat is nonlinear.
prop_concatLMBoundWrong :: ReprDemandArb a => [[a]] -> Property
prop_concatLMBoundWrong xss =
    fromPure1 concatLM xss `upperboundby` \_ d -> 2 * (sizeD 1 d + length xss) + 1

qc_concatLMBoundWrong :: IO ()
qc_concatLMBoundWrong = quickCheck (prop_concatLMBoundWrong :: [[Int]] -> Property)

-- Alternative bound not in paper; also falsified
prop_concatLMBoundWrong' :: ReprDemandArb a => [[a]] -> Property
prop_concatLMBoundWrong' xss =
    fromPure1 concatLM xss `upperboundby` \_ _ -> 2 * length xss + length (concat xss) + 2

-- The correct bound:
prop_concatLMBound :: ReprDemandArb a => [[a]] -> Property
prop_concatLMBound xss =
    fromPure1 concatLM xss `upperboundby` \_ d -> (sizeD 1 d + 1) * (length xss + 1)

qc_concatLMBound :: IO ()
qc_concatLMBound = quickCheck (prop_concatLMBound :: [[Int]] -> Property)


{-
    map :: (a -> b) -> [a] -> [b]
    map _ []     = []
    map f (x:xs) = f x : map f xs
-}
mapMM :: Th (Th a -> MemoristM b) -> Th (ListT a) -> MemoristM (ListT b)
mapMM tf txs = do
    tick
    xs <- force txs
    case xs of
        NilT -> return NilT
        ConsT ty tys -> do
            tz <- lazy $ do
                f <- force tf
                f ty
            tzs <- lazy $ mapMM tf tys
            return $ ConsT tz tzs


-- NOTE: fusion examples including the mapSucc one should all work even
-- after -O2 optimized compilation since the optimization does not
-- optimize through monadic definitions afaik.
-- This means we can actually use this framework to compare fused vs unfused directly,
-- although obviously the underlying program (the unfused version) will
-- be less efficient to actually execute.

-- A fusion example: mapSucc
--      map succ . mapp succ     vs    map (succ . succ)
-- The former need one more pass over the input list.
--
-- NOTE: no tests yet

mapSuccM1 :: Th (ListT Int) -> MemoristM (ListT Int)
mapSuccM1 txs = do
    tick
    tf <- lazy $ return succM
    tzs <- lazy $ mapMM tf txs
    mapMM tf tzs

mapSuccM2 :: Th (ListT Int) -> MemoristM (ListT Int)
mapSuccM2 txs = do
    tick
    tf <- lazy $ composeM succM succM
    mapMM tf txs

succM :: Th Int -> MemoristM Int
succM tn = do
    tick
    n <- force tn
    return $ n + 1

{-
    concatMap :: (a -> [b]) -> [a] -> [b]
    concatMap f = foldr ((++) . f) []
-}
concatMapM :: Th (Th a -> MemoristM (ListT b)) -> Th (ListT a) -> MemoristM (ListT b)
concatMapM tf txs = do
    tick
    g <- return $ curryKM $ appendM
    tk <- lazy $ return . uncurryKM =<< composeM g =<< force tf
    tn <- lazy $ return NilT
    foldrM tk tn txs

{-
    concatMap' :: (a -> [b]) -> [a] -> [b]
    concatMap' f xs = concat $ map f xs
-}
concatMapM' :: Th (Th a -> MemoristM (ListT b)) -> Th (ListT a) -> MemoristM (ListT b)
concatMapM' tf txs = tick >> (concatM =<< lazy (mapMM tf txs))

singletonM :: Th a -> MemoristM (ListT a)
singletonM tx = do
    tick
    tn <- lazy $ return NilT
    return $ ConsT tx tn

cmsM1 :: Th (ListT a) -> MemoristM (ListT a)
cmsM1 txs = do
    tf <- lazy $ return singletonM
    concatMapM tf txs

cmsM2 :: Th (ListT a) -> MemoristM (ListT a)
cmsM2 txs = do
    tf <- lazy $ return singletonM
    concatMapM' tf txs

cmsCost :: [Int] -> (Cost,Cost)
cmsCost xs = (infcost (fromPure1 cmsM1 xs) fullDemand, infcost (fromPure1 cmsM2 xs) fullDemand)

{-
    NOTE on the two cms cost:
    
    For cmsM1:
    concat over list of n singletons is ~3n when demanding in full:
        - foldr over n element lists,
        - append actually 2n, each elemment in the element list takes 1,
            but each ([] ++ _) also takes 1, and there happens to
            be n elements inside inner lists in total *and* n inner lists (thus n of []++_)
    These above all get "truncated" proportionally if demanded less.
    Additionally consider applying f (the singleton function) to each element.
    So ~4n in total; with 1 constant cost to outermost concatMap.

    For cmsM2:
    Similar, but one additional pass. So ~5n in total.
-} 

prop_cmsM1Bound :: ReprDemandArb a => [a] -> Property
prop_cmsM1Bound xs = fromPure1 cmsM1 xs `upperboundby` \_ d -> 4 * sizeD 1 d + 1

qc_cmsM1Bound :: IO ()
qc_cmsM1Bound = quickCheck (prop_cmsM1Bound :: [Int] -> Property)

prop_cmsM2BoundWrong :: ReprDemandArb a => [a] -> Property
prop_cmsM2BoundWrong xs = fromPure1 cmsM2 xs `upperboundby` \_ d -> 4 * sizeD 1 d + 1

qc_cmsM2BoundWrong :: IO ()
qc_cmsM2BoundWrong = quickCheck (prop_cmsM2BoundWrong :: [Int] -> Property)

-- If we test for slightly larger input, we can hope for a more informative counterexample.
prop_cmsM2BoundWrong' :: Property
prop_cmsM2BoundWrong' = forAll larger prop_cmsM2BoundWrong
    where larger = sized $ \k -> chooseInt (10, k + 10) >>= \m -> vectorOf m arbitrary :: Gen [Int]

qc_cmsM2BoundWrong' :: IO ()
qc_cmsM2BoundWrong' = quickCheck prop_cmsM2BoundWrong'

-- Correct bound
prop_cmsM2Bound :: ReprDemandArb a => [a] -> Property
prop_cmsM2Bound xs = fromPure1 cmsM2 xs `upperboundby` \_ d -> 5 * sizeD 1 d + 1

qc_cmsM2Bound :: IO ()
qc_cmsM2Bound = quickCheck (prop_cmsM2Bound :: [Int] -> Property)

{-
    filter _ []    = []
    filter pred (x:xs)
        | pred x         = x : filter pred xs
        | otherwise      = filter pred xs
-}
filterM :: Th (Th a -> MemoristM Bool) -> Th (ListT a) -> MemoristM (ListT a)
filterM tf txs = do
    tick
    xs <- force txs
    case xs of
        NilT -> return NilT
        ConsT ty tys -> do
            f <- force tf
            b <- f ty
            if b then do
                tzs <- lazy $ filterM tf tys
                return $ ConsT ty tzs
            else filterM tf tys

{-
    zipWith :: (a->b->c) -> [a]->[b]->[c]
    zipWith f [] _ = []
    zipWith f _ [] = []
    zipWith f (x:xs) (y:ys) = f x y : zipWith f xs ys
-}
zipWithM :: Th (Th a -> Th b -> MemoristM c) -> Th (ListT a) -> Th (ListT b) -> MemoristM (ListT c)
zipWithM tf txs tys = do
    tick
    xs <- force txs
    case xs of
        NilT -> return NilT
        ConsT tx txs' -> do
            ys <- force tys
            case ys of
                NilT -> return NilT
                ConsT ty tys' -> do
                    tz <- lazy $ do
                        f <- force tf
                        f tx ty
                    tzs <- lazy $ zipWithM tf txs' tys'
                    return $ ConsT tz tzs
