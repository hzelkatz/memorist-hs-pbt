# Property-based testing of lazy evaluation cost in Haskell

This repo contains a QuickCheck-based property-based testing framework implemented in Haskell for testing specifications about lazy evaluation cost of functions and programs.
It also contains several case studies, such as some common first- and higher-order list functions (also including the `replicate` function that works on potentially infinite lists), the insertion sort and merge sort algorithms, the batched queue and Okasaki's banker's queue, and an infinite-list based implementation of NewtonRaphson approximation.


## Getting Started

### Haskell and GHC

The framework is implemented in the functional language Haskell, specifically with the GHC 2021 language set, and requires [GHC, the Glasgow Haskell Compiler](https://www.haskell.org/ghc/), for compilation.

We have used GHC version 9.10.3, which can be installed using [`ghcup`](https://www.haskell.org/ghcup/) or [Stack](https://docs.haskellstack.org/en/stable/).
The implementation might work with newer versions of GHC, although we have not tested yet.

This version of GHC also requires `cabal-install` version 3.10.2.0 or later.

More information about GHC 9.10.3 can be found [here](https://www.haskell.org/ghc/download_ghc_9_10_3.html).


### Compiling Source Code

Run
```
stack build
```

Alternatively, if `cabal` is preferred:
```
cabal build
```


### Running the tests

After compilation, run
```
stack exec -- memorist
```
This tests all properties described in the paper, plus a few more.

To change the number of tests run for each property, simply provide the number as an argument, e.g.:
```
stack exec -- memorist 1000
```
The default argument is 1000.

Additional notes:
- Property-based testing does not guarantee that a counterexample can always be found when the property does not hold.
  So for examples specified with incorrect bounds, it is possible to have a run that passes all tests.
  Increasing numbers of tests can often make it more likely to discover a counterexample.
  For the examples included here, 1000 tests per property typically work well.
- Some examples are expected to run slower than the others, since some of the functions we studied are less efficient in general.


## Directory Structure

The directory is structured as follows:
* `Memorist/`
  * `Base/`
    * `ANT.hs` - the Memorist monad based on our variant of the Memorist Semantics that uses ancestral thunk naming (main contribution of the current paper)
    * `Core.hs` - core monadic structures underlying the Memorist monad
    * `Extension.hs` - some useful monadic combinators
    * `Strict.hs` - the Memorist monad based on the original Memorist Semantics
    * `Thunk.hs` - thunk representations and related components
  * `Data/`
    * `Interface/`
      * `Data.hs` - interface for Memorist representation types
      * `Demand.hs` - interface for demand representation types
    * `Interface.hs`
    * `List.hs` - Memorist representation and demand for lists
  * `Example/` - case studies
    * `Queue/`
      * `Bankers.hs` - Okasaki's banker's queue
      * `Base.hs` - queue interface and traces
      * `Batched.hs` - the batched queue
      * `BatchedLazy.hs` - a 'lazy' version of the batched queue
    * `List.hs` - functions on lists
    * `ListSort.hs` - sorting algorithms on lists, including insertion sort and merge sort
    * `NewtonRaphson.hs` - Newton-Raphson approximation
    * `Util.hs`
  * `Infer/`
    * `Infer.hs` - lazy cost derivation and testing interface
  * `Memorist.hs` - re-exporting the Memorist monad


## References

The framework here is based on a lazy variant of the Memorist Semantics.

The Memorist Semantics is originally introduced in [Li et al. (2026)](https://doi.org/10.1007/978-3-032-22720-1_17).
