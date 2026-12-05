# Proof of the restricted tower comparison of Hecke components

The theorem `restrictedTowerBaseChangeHeckeComponent` in
`Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentProof`
proves `RestrictedTowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}` at
all four universe parameters, with no hypotheses.
[Statement](RestrictedTowerBaseChangeHeckeComponentStatement.md)

## The statement

The statement is the comparison B6 for a prime cyclic tower `T` from `F` to
`K`, restricted to supercuspidal chains. Let `v` be a finite place of `F`
with a single place `w` of `K` above it. Let `D` and `D'` be unitary chains of
successive weak base changes along `T`. They start at cuspidal realizations
`S` and `S'` of `GL_(r+1)` over `F` with unitary central characters, and end
at families `μ` and `μ'` of unitary Hecke characters of `K`. Every constituent
of both chains, at every level, has a supercuspidal component at every place
above `v` (`IsobaricChain.IsSupercuspidalAbove`). Suppose the components of
`μ` and `μ'` at `w` do not agree after any reindexing
(`¬ HeckeFamily.SameFiniteComponentsAt μ μ' w.1`). Then for spectral
presentations `P` of `S` and `P'` of `S'` whose components at `v` are
supercuspidal, these two components are not isomorphic.

The statement is derived from the local comparison of Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter III, Theorem 5.1 (strong lifting), printed pp. 212–213,
applied along the successive steps of the tower. The statement's page gives
the full derivation and its other sources.

## Proof

The Lean proof is the single term

```lean
restrictedTowerBaseChangeHeckeComponentLocalReduction.{uF, uK, uV, uW}
  isobaricWeakBaseChangeLocalConstituents.{uK, uK, uV, uW}
```

It applies two theorems of the Library.

1. `restrictedTowerBaseChangeHeckeComponentLocalReduction` (module
   `Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentLocalReduction`)
   proves
   `RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement.{uF, uK, uV, uW}`.
   This is the implication from the adjacent-step comparison
   `IsobaricWeakBaseChangeLocalConstituentsStatement.{uK, uK, uV, uW}` to the
   restricted tower comparison at `{uF, uK, uV, uW}`. Its proof is by
   contradiction. Assume the components of `S` and `S'` at `v` are
   isomorphic. The proof transports the equality of their local classes to
   the bottom level of the tower. It then applies the adjacent-step
   comparison at every step, at the restriction of `w` to each level. Finally
   it transports the resulting equality of local constituent multisets to
   `K`. There it reads the equality as agreement of the components of `μ` and
   `μ'` at `w`, contradicting the hypothesis.
   [Reduction proof](RestrictedTowerBaseChangeHeckeComponentLocalReduction.md)
2. `isobaricWeakBaseChangeLocalConstituents` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsProof`)
   proves `IsobaricWeakBaseChangeLocalConstituentsStatement` at all four
   universe parameters. Let `E/F` be a cyclic extension of number fields and
   `v` a finite place of `F` with a single place `w` of `E` above it. Let `C`
   and `D` be weak base changes of unitary isobaric data `A` and `B` over `F`,
   themselves unitary. Suppose the constituents of `A` and `B` have
   supercuspidal components at `v`, and those of `C` and `D` at `w`. Then
   equality of the local constituent multisets of `A` and `B` at `v` implies
   equality of those of `C` and `D` at `w`. Its proof compares the orders at
   `s = 0` of local gamma factors of pairs.
   [Adjacent-step proof](IsobaricWeakBaseChangeLocalConstituentsProof.md)

The theorem instantiates the second theorem at `{uK, uK, uV, uW}`, the
universes the reduction requires. Every level of the tower is an intermediate
field of `K/F`, so both fields of each step are types in the universe `uK`.
It passes the instance to the first theorem at `{uF, uK, uV, uW}`.

The inspected theorem depends only on the axioms `propext`, `Classical.choice`
and `Quot.sound`.
