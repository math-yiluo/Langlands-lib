# Reducibility of an adjacent relative induction from a block intertwiner

## Generic helpers

- `ObjectRepFiltration.gradedRepresentation_apply_eq_smul`: for a field `k`, a monoid
  `G` and a filtration `s` of a representation `A` in `Rep k G`, an element acting on `A`
  by a scalar `c` acts by `c` on every graded piece.
- `exists_proper_subrepresentation_of_not_isIrreducible`: a smooth representation over
  `ℂ` with a nonzero carrier that is not irreducible has an invariant subspace other than
  `0` and the whole space.

In the next three items `G` is a locally compact nonarchimedean topological group, `U`
a closed subgroup normalized by a subgroup `M`, `A` a smooth representation of `G` over
`ℂ`, and `normalizedJacquetFunctor U M` the Library's normalized Jacquet functor (the
`U`-coinvariants twisted by the inverse half modulus `closedInverseHalfCharacter`).

- `normalizedJacquetFunctor_exists_smul_of_relations`: if `A(m) v - c v` lies in the
  `U`-coinvariant relations for all `v`, then `m` acts on the normalized Jacquet module
  by a scalar (namely `δ^{-1/2}(m) c`).
- `normalizedJacquetFunctor_sub_smul_mem_relations`: conversely, if `m` acts on the
  normalized Jacquet module by `c`, then `A(m) v - (δ^{-1/2}(m))^{-1} c v` lies in the
  relations for every `v`.
- `normalizedJacquetFunctor_subrepresentation_exists_sub_smul_mem_relations`: the same
  for the smooth subrepresentation on an invariant subspace `S`, read with Mathlib's
  `S.toRepresentation` and an element `g = m` of `G`.

## The main theorem

Setting: `F` is a nonarchimedean local field, `σ` a central 2-cocycle on `GL_{md}(F)`
with values in the `n`-th roots of unity, with splitting data `D`, and `(n : F) ≠ 0`.
`I` is the root subset of the uniform shape `(d, …, d)` with `m` blocks (`0 < d`), and
`J` that of the shape obtained by merging blocks `k` and `k + 1` (`k + 1 < m`,
`BlockShape.adjacentMerge`). The relative induction `i^J_I` is `kpLeviInduction`, and
`kpAdjacentSwappedWord` is the conjugate (`conjugationFunctor`) of a representation of
`M̃_I` by the lift `kpUniformPermutationLift` of the transposition of blocks `k` and
`k + 1`.

`kpAdjacentInduction_not_isIrreducible_of_blockIntertwiner` assumes:

- `X` is a smooth representation of `M̃_I`, cuspidal (`IsKPStandardCuspidal`), with a
  nonzero vector;
- `z ∈ M̃_I` is central in `M̃_I` and acts on `X` by `a` and on its swapped word by
  `b`, with `a ≠ b`;
- `ι : L →* M̃_J` is a homomorphism from a group `L` with
  `M̃_J = (M̃_I ∩ M̃_J) · ι(L)`, `U₂ ≤ L` is carried by `ι` into the relative radical
  `Ũ_I ∩ M̃_J`, and `z₂ ∈ L` has `ι(z₂) = z` in the cover;
- `σ₂` is a representation of `L` with a nonzero intertwiner `f` into the restriction of
  `i^J_I X` along `ι`, and `σ₂(z₂) w - c w` lies in the `U₂`-coinvariant relations of
  `σ₂` for every `w`.

The conclusion is that `i^J_I X` is not irreducible.

Proof. If it were irreducible, `FiniteIndexRestriction.sub_smul_mem_relations_of_hom`
(module `HomTranslateEigenvalue`) would make `z` act by `c` modulo the relations of `i^J_I X`, hence by a single scalar
`c'` on its normalized relative Jacquet module (`kpLeviJacquet`). The Library's
`kpLeviSelfJacquet_two_factor_filtration` (with `kpLeviCuspidalGeometricLemma`) gives a
filtration of that Jacquet module with graded pieces isomorphic to `X` and to its swapped
word. Then `z` acts by `c'` on both, so `a = c' = b`, a contradiction.

## Origin

This is a derived scalar criterion for the reducibility of an adjacent relative
induction; it is not a statement of the paper. Kaplan, Lapid and Zou
(doi:10.1090/ert/659), §5.5 and Proposition 5.7, describe the Jacquet modules of
parabolic inductions of cuspidal representations by the geometric lemma; here the
relative geometric lemma of an adjacent pair gives the two graded pieces (`X` and its
swapped word), which the central element `z` separates. A nonzero map from a
representation on whose coinvariants `z` acts by a single scalar then forbids
irreducibility. The criterion is used to transfer to the covered Levis of segments the
reducibility of `(ρ × ρν^{±s_ρ})_ω` for a genuine irreducible cuspidal representation
`ρ` and a compatible character `ω` (their Proposition 6.10(2)), which serves the segment
formulas of their Proposition 7.2.
