module Main where

import System.Environment (getArgs)
import Test.QuickCheck

import Memorist.Example.List
import Memorist.Example.ListSort
import Memorist.Example.Queue.Base ( LSTrace, SeqTrace )
import Memorist.Example.Queue.Batched
import Memorist.Example.Queue.Bankers


main :: IO ()
main = do
    (success, size) <- do
        args <- getArgs
        case args of
            [n, s]    -> pure (read n, read s)
            [n]       -> pure (read n, 1000)
            _         -> pure (1000,   1000)
    putStrLn ""
    mapM_
        (\(name,mres) -> do
            res <- mres
            putStrLn (name ++ " :\n" ++ output res))
        (tests (buildArgs success size))

test1 :: Testable p => Int -> Int -> p -> IO ()
test1 maxSuccess maxSize = quickCheckWith stdArgs { maxSuccess = maxSuccess, maxSize = maxSize }


data Prop = forall p. Testable p => Prop p

tests :: Args -> [(String, IO Result)]
tests args = map (\(n, Prop p) -> (n, quickCheckWithResult args p)) props

props :: [(String, Prop)]
props =
    [
      ("head, constant cost", Prop (prop_headCost :: NonEmptyList Int -> Property))
    , ("tail, constant cost", Prop (prop_tailCost :: NonEmptyList Int -> Property))
    , ("(++) (list append), correct linear bound", Prop (prop_appendBound :: [Int] -> [Int] -> Property))
    , ("(++) (list append), with infinite lists as input", Prop (prop_appendBoundInf :: InfiniteList [Int] -> InfiniteList [Int] -> Property))
    , ("reverse (canonical version), correct linear bound", Prop (prop_reverseCost :: [Int] -> Property))
    , ("reverse (naive version), incorrect linear bound", Prop (prop_reverseNaiveCostFail :: [Int] -> Property))
    , ("reverse (naive version), correct quadratic bound", Prop ((prop_reverseNaiveUBound :: [Int] -> Property)))
    , ("take, correct linear bound", Prop (prop_takeBound :: Int -> [Int] -> Property))
    , ("take, with infinite lists as input", Prop (prop_takeBoundInf :: Int -> InfiniteList Int -> Property))
    , ("take, correct linear bound involving length of input list", Prop (prop_takeBoundFin :: Int -> [Int] -> Property))
    , ("replicate, linear bound", Prop (prop_replicateBound :: Int -> Int -> Property))
    , ("replicate, linear bound specified with external demand", Prop (prop_replicateBound' :: Int -> Int -> Property))
    , ("concat (using foldr), correct linear bound", Prop (prop_concatMBound :: [[Int]] -> Property))
    , ("concat (using foldl), incorrect linear bound", Prop (prop_concatLMBoundWrong :: [[Int]] -> Property))
    , ("concat (using foldl), correct quadratic bound", Prop (prop_concatLMBound :: [[Int]] -> Property))
    , ("cmsM1 (fused concatMap example), correct linear bound with smaller factor than cmsM2", Prop (prop_cmsM1Bound :: [Int] -> Property))
    , ("cmsM2 (unfused concatMap example), incorrect linear bound (testing the same bound as cmsM1)", Prop (prop_cmsM2BoundWrong :: [Int] -> Property))
    , ("cmsM2 (unfused concatMap example), correct linear bound with larger factor than cmsM1", Prop (prop_cmsM2Bound :: [Int] -> Property))
    , ("insertionSort, incorrect logarithmic bound", Prop (prop_insertionSortBoundWrong :: [Int] -> Property))
    , ("insertionSort, correct quadratic bound", Prop (prop_insertionSortBound :: [Int] -> Property))
    , ("insertionSort, with already sorted input, correct linear bound", Prop (prop_insertionSortSortedBound :: SortedList Int -> Property))
    , ("mergesort, correct logarithmic bound", Prop (prop_mergesortUBound :: [Int] -> Property))
    , ("mergesort, with already sorted input, incorrect linear bound", Prop (prop_mergesortSortedWrong :: SortedList Int -> Property))
    , ("enqueue (batched queue), correct amortized cost according to the conventional physicists method", Prop (prop_batchedEnqAmortized :: Batched Int -> Int -> Property))
    , ("dequeue (batched queue), correct amortized cost according to the conventional physicists method", Prop (prop_batchedDeqAmortized :: Batched Int -> Property))
    , ("batched queue (testing on randomly generated sequences of operations), constant amortized cost", Prop (prop_batchedRunTraceCost :: SeqTrace Int -> Property))
    , ("batched queue (testing on randomly generated branching traces of operations modelling persistent use), nonconstant amortized cost (expecting failure)", Prop (prop_batchedRunTraceCost :: LSTrace Int -> Property))
    , ("enqueue (banker's queue), correct amortized cost according to Okasaki's physicists method", Prop (prop_bankersEnqAmortized :: Bankers Int -> Int -> Property))
    , ("dequeue (banker's queue), correct amortized cost according to Okasaki's physicists method", Prop (prop_bankersDeqAmortized :: Bankers Int -> Property))
    , ("banker's queue (testing on randomly generated branching traces of operations modelling persistent use), correct constant amortized cost", Prop (prop_bankersRunTraceCost :: LSTrace Int -> Property))
    ]

buildArgs :: Int -> Int -> Args
buildArgs maxSuccess maxSize =
    stdArgs { maxSuccess = maxSuccess, maxSize = maxSize, chatty = False }
