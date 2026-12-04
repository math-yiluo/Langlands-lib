# A coinvariant scalar on a proper subrepresentation of an adjacent relative induction

Setting: `F` is a nonarchimedean local field, `σ` a central 2-cocycle on `GL_{md}(F)`
with values in the `n`-th roots of unity, with splitting data `D`, and `(n : F) ≠ 0`.
`I` is the root subset of the uniform shape with `m` blocks of size `d > 0`, and `J` that
of the shape merging blocks `k` and `k + 1` (`k + 1 < m`). The relative induction
`i^J_I` is `kpLeviInduction`.

## The theorem

`kpAdjacentInduction_exists_coinvariant_scalar` assumes:

- `Y` is an irreducible cuspidal (`IsKPStandardCuspidal`) smooth representation of
  `M̃_I`;
- `Y` is not isomorphic to its swapped word `kpAdjacentSwappedWord` (no equivalence of
  the representations exists);
- the relative induction `i^J_I Y` is not irreducible;
- `z ∈ M̃_I` acts on `Y` by the scalar `a`, and `z' ∈ M̃_J` is the same element of the
  cover.

The conclusion: some invariant subspace `V ≠ 0` of `i^J_I Y` and some `c ∈ ℂ` satisfy
`V(z') w - c w ∈ relations` for every `w ∈ V`, where the relations are those of the
`Ũ_I ∩ M̃_J`-coinvariants of `V` with the trivial character.

## Proof

The relative Jacquet module of `i^J_I Y` maps onto `Y` (the counit of Frobenius
reciprocity is surjective, `kpLeviFirstAdjunction_counit_surjective`), so `i^J_I Y` is
nonzero, by exactness of `kpLeviJacquet`. Being reducible, it has an invariant subspace
`S` other than `0` and the whole space
(`exists_proper_subrepresentation_of_not_isIrreducible`). By the Library's
`kpAdjacentRelativeJacquet_of_proper_subrepresentation`, with
`kpLeviCuspidalGeometricLemma` and `kpLeviParabolicStages`, the relative Jacquet
module of `S` is isomorphic to `Y`, so `z` acts on it by `a`. The relative Jacquet
module is the normalized Jacquet module of `S` read on `M̃_I` through
`subgroupOfContinuousEquiv`.
`normalizedJacquetFunctor_subrepresentation_exists_sub_smul_mem_relations` turns this
scalar action into the coinvariant relation, with `c = δ^{-1/2}(z)^{-1} a`.

## Origin

This is a derived step, not a statement of Kaplan, Lapid and Zou (doi:10.1090/ert/659).
Their Proposition 6.10(2) (p. 1081) concerns a single genuine irreducible cuspidal
representation `ρ` of a cover of `GL_r`: there is a unique `s_ρ > 0` such that, for a
compatible character `ω` and real `s`, the induction `(ρ × ρν^s)_ω` is reducible exactly
when `s = ±s_ρ`. (By their Proposition 6.10(1), a difference of exponents alone does not
give reducibility for two unrelated cuspidal representations.) The theorem here does not
use that result: it takes the reducibility of the relative induction as a hypothesis
(`hred`) and extracts from it the datum required by
`kpAdjacentInduction_not_isIrreducible_of_mergedBlock`: a nonzero subrepresentation on
whose coinvariants a central element acts by a single scalar. It serves the segment
formulas of their Proposition 7.2 (p. 1082).
