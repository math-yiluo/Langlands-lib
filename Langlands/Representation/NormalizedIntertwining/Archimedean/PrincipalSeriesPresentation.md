# Presentations for the principal series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesPresentation`.

For `F = ℝ` and `F = ℂ` with their Borel σ-algebras, this module proves the existence statement
for blocks of size one, `PrincipalSeriesPresentationExistenceFor F` (module
`Archimedean.UnnormalizedExistenceInputs`): for every additive Haar measure `μ` on `F`, every
block shape `B` of `N` all of whose blocks have size one, every family `π` of irreducible
admissible blocks of `GL_1(F)` and every permutation `σ` of the blocks, the unnormalized
intertwining operator `M(σ, π, ·)` has a presentation in the sense of
`IsUnnormalizedPresentation`. These are the principal series of `GL_N(F)` induced from the
Borel subgroup; the result is the classical meromorphic continuation of their standard
intertwining integrals.

## Main results

- `principalSeriesPresentationExistence_real : PrincipalSeriesPresentationExistenceFor ℝ`.
- `principalSeriesPresentationExistence_complex : PrincipalSeriesPresentationExistenceFor ℂ`.
- `principalSeriesPresentationReduction : PrincipalSeriesPresentationReduction`: the reduction
  statement of module `Archimedean.UnnormalizedExistenceInputs`, whose hypotheses (integrability
  of majorants over `ℝ` and over `ℂ`) are not used.

## Proof

Over `ℝ`. Write `B = ⟨len, size, pos, sum⟩`. Since every block has size one, `size` is the
constant function `1`, and then `len = N`; after these substitutions `B` is the shape
`singletons N`. Each block `π a` is an irreducible admissible block of `GL_1(ℝ)`, so by
`exists_realCharacterData_of_block` (module `Archimedean.AdjacentSimplePresentation`) there is a
`RealCharacterData` `d a`, a character `sgn^ε |·|^e` of `ℝˣ`, whose composite with the
determinant lies in the space of `π a` and satisfies `v(g) = (d a)(det g) v(1)` for every
`K`-finite vector `v`. With these data, `exists_real_singleton_strictConePresentation` (module
`Archimedean.SingletonStrictCone`), applied with the admissibility half of the hypothesis on the
blocks, gives a presentation `P` of `M(σ, π, ·)` that is a strict-cone presentation for the
exponents `e_k` of the characters: it is regular, and its value is the convergent defining
integral, at every `s` with `Re(s_i - s_j + e_i - e_j) > 0` for all inversions `(i, j)` of `σ`.
`IsStrictConePresentation.isUnnormalizedPresentation` turns it into an unnormalized
presentation, with threshold `∑_k |Re e_k|`.

Over `ℂ` the proof is the same, with `exists_complexCharacterData_of_block` and
`exists_complex_singleton_strictConePresentation`.
