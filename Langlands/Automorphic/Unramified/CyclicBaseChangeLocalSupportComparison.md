# Lattice comparison for local supports of cyclically related isobaric data

The module `Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparison`
proves `IsobaricData.CyclicBaseChangeLocalSupportComparisonStatement` as the
theorem `IsobaricData.cyclicBaseChangeLatticeMap_localSupport`, at independent
universe levels `uK uV uF uE uP uQ`, with no hypotheses beyond those of the
statement.

## Results

- `IsobaricData.localSupportLattice_bind`: for a cyclic prime-degree step `S`
  of p-adic fields, a local map `Ch : CyclicBaseChangeMap S` and a support
  multiset `s` over `S.base`,
  `cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base s)` equals
  `localSupportLattice S.top (s.bind (fun a => Ch a.1 a.2))`: the lattice map
  of `Ch` agrees with applying `Ch` to every occurrence of `s`, with
  multiplicities.
- `IsobaricData.cyclicBaseChangeLatticeMap_localSupport`: the target
  statement. Assuming `Unramified.CyclicStrongBaseChangeSupportStatement`, for
  `Ch` certified by σ-lifts, a cyclic extension `E/F` of number fields of
  degree `S.degree`, unitary isobaric data `DE` weakly lifting `DF`, a finite
  place `v` of `F` with a unique place `w` above it, identifications `αF`,
  `αE` of `S.base`, `S.top` with the completions at `v`, `w` commuting with the
  completion map, and attached local supports `sF` of `DF` and `sE` of `DE`,
  `cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base sF)` equals
  `localSupportLattice S.top sE`.

## Proof

*The lattice map on support multisets.* A private lemma unfolds
`localSupportLattice`: the lattice element of a multiset is the sum of the
basis elements `generator ⟨r + 1, π⟩` over its occurrences `⟨r, π⟩`. On a
single occurrence, `extend_generator` evaluates `cyclicBaseChangeLatticeMap`,
which is defined with `extend` on basis elements, as the sum of the basis
elements of the multiset `Ch r π` (the predecessor of the rank `r + 1` and the
accompanying rank cast reduce definitionally to `r` and `π`); this is the
lattice element of `Ch r π`.
Induction on the multiset `s` (`Multiset.induction_on`), with additivity of
both maps and `Multiset.cons_bind`, gives `localSupportLattice_bind`.

*The comparison.* The first clause (N′) of
`Unramified.CyclicStrongBaseChangeSupportStatement`, applied to exactly the
hypotheses of the target and the support `sF`, shows that
`sF.bind (fun x => Ch x.1 x.2)` is a local support of `DE` at `w` through
`αE`. The given `sE` is a local support of the same datum at the same place
through the same identification, so `IsobaricData.HasLocalSupercuspidalSupport.eq`
(module `Langlands.Automorphic.IsobaricLocalSupportUniqueness`) gives
`sF.bind (fun x => Ch x.1 x.2) = sE`. Rewriting the right-hand side of
`localSupportLattice_bind` for `sF` with this equality proves the target.
