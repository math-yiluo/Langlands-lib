# Irreducible images of maps from upper to opposite induction

Module `Langlands.Representation.Classification.RelativeOppositeImage`.

## Declarations

Fix a p-adic field `F` with topological datum `T`, a block shape `B` of `n` and a
representation `μ` of the block Levi.

- `RelativeOppositeImage.upper T B μ` is the normalized upper parabolic induction
  `T.normalizedParabolicInduced B μ.ρ` as a smooth representation of `GL_n(F)`.
- `RelativeOppositeImage.opposite T B μ` is the normalized opposite parabolic induction
  `T.normalizedOppositeParabolicInduced B μ.ρ` as a smooth representation.
- `RelativeOppositeImage.isIrreducible_image`. Let `0 < n`, `S` a block refinement of `B`,
  `τ` a representation of the refined Levi, `μ` irreducible and admissible, and `m > 0`
  with `HasJordanHolderMultiplicity (innerJacquet T B S μ) τ m` and
  `HasJordanHolderMultiplicity (ambientJacquet T B S μ) τ m` (the refined opposite
  Jacquet module of `μ` and the composed opposite Jacquet module of its upper induction
  contain `τ` the same positive number of times). Then the image of every nonzero
  intertwiner `upper T B μ → opposite T B μ` is irreducible.

## Proof

Apply `Classification.isIrreducible_image_of_threshold` to the exact functor
`ComposedOppositeJacquet.functor T B S`, with `X = upper T B μ`, `Y = opposite T B μ`
and the count `m`. Its object at `X` is `ambientJacquet T B S μ`.

- A nonzero quotient `P` of `X` is admissible
  (`Unramified.SphericalExistence.isAdmissible_of_surjective` with block Iwahori
  factorizations). Second adjointness (`Parabolic.normalizedSecondAdjointness`) turns
  the quotient map into a nonzero map from `μ` to the coarse opposite Jacquet module of
  `P`, injective because `μ` is irreducible. The refined opposite Jacquet functor keeps
  it injective, and transitivity identifies the target with the composed module of `P`.
  So `innerJacquet T B S μ` embeds into the composed module of `P`, and every count of
  `τ` there is at least `m` (`jordanHolderInjectiveMonotonicity`).
- A nonzero subrepresentation `P` of `Y` gives, by the reciprocity of opposite induction
  `OppositeSupport.reciprocityEquiv`, a nonzero map from the coarse opposite Jacquet
  module of `P` to `μ`, surjective because `μ` is irreducible. Its refined map, composed
  with the transitivity equivalence, surjects the composed module of `P` onto
  `innerJacquet T B S μ`, so every count of `τ` there is at least `m`
  (`jordanHolderSurjectiveMonotonicity`).

## Provenance

The quotient calculation follows `glRelativePositiveTotalHead`. The proof applies
Silberger's multiplicity argument (1978, Lemma 5.6) to images in the opposite induction.
