# Presentations of simple intertwining operators for blocks of size one

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation`.

This module proves `PrincipalSeriesSimplePresentationFor ℝ` and
`PrincipalSeriesSimplePresentationFor ℂ` (module `Archimedean.UnnormalizedExistenceInputs`),
where `ℝ` and `ℂ` carry their standard Borel σ-algebras (`Real.measurableSpace`,
`Complex.measurableSpace`): for every additive Haar measure `μ` on `F`, every block shape `B` of `N` whose blocks all have size
one, every family `π` of irreducible admissible blocks of `GL_1(F)` and every simple
transposition `(i j)`, `j = i + 1`, of the blocks, the unnormalized intertwining operator
`M((i j), π, ·)` has a presentation (`IsUnnormalizedPresentation`). It follows that
`PrincipalSeriesSimplePresentationReduction` holds; the integrability hypotheses
`IntertwiningMajorantIntegrabilityFor ℝ` and `IntertwiningMajorantIntegrabilityFor ℂ` of that
statement are not used.

## Characters of blocks of `GL_1(F)`

- `GLOneBlock.scalar_det`: every `g ∈ GL_1(F)` is the scalar matrix of its determinant.
- `GLOneBlock.continuous_scalar`: the scalar map `Fˣ → GL_1(F)` is continuous.
- `GLOneBlock.exists_continuousCharacter`: for an irreducible admissible block `b` of `GL_1(F)`
  there is a continuous character `η : Fˣ →ₜ* ℂˣ` such that `η ∘ det` lies in the space of `b`
  and every `K`-finite vector `v` of `b` is `v(g) = η(det g) v(1)`. Proof:
  `GLOneBlock.exists_character` (module `Archimedean.GLOneBlockCharacter`) gives a
  multiplicative `K`-finite function `χ` with `χ(1) = 1` spanning the `K`-finite vectors; `χ` is
  continuous because the functions of a block are smooth, and `η(x) = χ(scalar x)`.
- `exists_realCharacterData_of_block`, `exists_complexCharacterData_of_block`: the character `η`
  is the character of some `RealCharacterData` (`sgn^ε |x|^e`) or `ComplexCharacterData`
  (`(z/|z|)^w |z|^{2e}`), by the classification of continuous characters of `ℝˣ` and `ℂˣ`
  (`exists_realCharacterParameters`, `exists_complexCharacterParameters`, modules
  `Langlands.LocalFactor.ArchimedeanCharacterExistence` and
  `Langlands.LocalFactor.ComplexCharacterExistence`).

## Main results

- `principalSeriesSimplePresentation_real : PrincipalSeriesSimplePresentationFor ℝ`.
- `principalSeriesSimplePresentation_complex : PrincipalSeriesSimplePresentationFor ℂ`.
- `principalSeriesSimplePresentationReduction : PrincipalSeriesSimplePresentationReduction`.

Proof. A block shape whose blocks all have size one has as many blocks as its rank, and is then
the shape `BlockShape.singletons N` (its proof fields are equal by proof irrelevance). The
characters of the blocks of `π` give data `d`, and `exists_real_adjacentPresentation`,
`exists_complex_adjacentPresentation` (module `Archimedean.AdjacentPresentation`) give the
presentation.
