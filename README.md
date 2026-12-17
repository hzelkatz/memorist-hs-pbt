# Property-based testing of lazy evaluation cost in Haskell

This repository contains a QuickCheck-based property-based testing framework implemented in Haskell
for testing cost specifications of lazily evaluated functions and programs,
as described in the paper "QuickChecking the Cost of Laziness over Infinite Structures".

It includes the framework's source code and several case studies:
some common first- and higher-order list functions, including (but not limited to) `++`, `take`, and `replicate`;
the insertion sort and merge sort algorithms;
and the batched queue and Okasaki's banker's queue.


## Getting Started

### Haskell and GHC

The framework is implemented in Haskell using the GHC 2021 language set
and requires [GHC, the Glasgow Haskell Compiler](https://www.haskell.org/ghc/) to compile.

The framework has been tested with GHC 9.10.3, which can be installed using
[`ghcup`](https://www.haskell.org/ghcup/) or [Stack](https://docs.haskellstack.org/en/stable/).
The implementation may work with newer versions of GHC, although we have not tested them.

This version of GHC also requires `cabal-install` 3.10.2.0 or later.

More information about GHC 9.10.3 can be found [here](https://www.haskell.org/ghc/download_ghc_9_10_3.html).


### Compiling Source Code

Run
```
stack build
```


### Running the tests

After compilation, run
```
stack exec -- memorist
```
This runs all the properties described in the paper, along with a few additional ones.

To change the number of tests run for each property, simply provide the number as an argument, e.g.:
```
stack exec -- memorist 1000
```
The default argument is 1000.

Additional notes:
- Property-based testing does not guarantee that a counterexample can always be found when the property does not hold.
  Therefore, examples with incorrect bounds may still pass all tests in a given run.
  Increasing the number of tests can make it more likely that a counterexample will be found.
  For the examples included here, 1000 tests per property typically work well.
- Some examples are expected to run more slowly than others because the functions studied are less efficient.


## Directory Structure

The source code in the `src` directory is organized as follows:
* `Memorist/`
  * `Base/`
    * `ANT.hs` - the Memorist monad based on our new variant of the Memorist Semantics that uses ancestral thunk naming (main contribution of the current paper)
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
    * `List.hs` - functions on lists
    * `ListSort.hs` - sorting algorithms on lists, including insertion sort and merge sort
  * `Infer/`
    * `Infer.hs` - lazy cost derivation and testing interface
  * `Memorist.hs` - re-exporting the Memorist monad


## References

As described in the paper, this framework is based on a variant of the Memorist Semantics.

The Memorist Semantics was originally introduced by [Li et al. (2026)](https://doi.org/10.1007/978-3-032-22720-1_17).
