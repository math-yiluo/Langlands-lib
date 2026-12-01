# The torsor trace with a reverse coefficient map

`Langlands/Geometry/EtaleTorsorStageTrace.lean`, namespace
`Langlands.Geometry.EtaleTorsorTrace`.

Let `P` be a finite geometric étale torsor over `X` with finite group `Γ`, with structure map
`proj P` and deck automorphisms `deck P γ`. In applications the cohomology of the total scheme
has coefficients in a sheaf `G` that is not the inverse image `π^* F` of the coefficients `F` of
the base, but is related to it by maps `A : π^* F ⟶ G` and `δ : G ⟶ π^* F` whose composite
`A ≫ δ` is `N • 𝟙` (for instance an inclusion of lattices and its reverse up to a power of a
prime). This module defines the trace `H^q(P.V.left, G) ⟶ H^q(X, F)` that first applies `δ`, and
computes its composites with the pullback with coefficient map `A`. The map `π` is allowed to be
any map equal to `proj P`, so that the statements apply to maps that are only propositionally
equal to the projection.

## Declarations

- `cohomology_additive'`: étale cohomology `cohomology Y R q` in a fixed degree is an additive
  functor (it is a right derived functor).
- `stageTrace P R hP q e F δ`, for `e : π = proj P`, a sheaf `F` on `X` and `δ : G ⟶ π^* F`:
  the map of `δ` (followed by `inverseImageCongr R e`) on cohomology, followed by
  `inverseImageTrace P R hP q`.
- `pullback_stageTrace`: if `A ≫ δ = N • 𝟙`, then
  `cohomologyPullbackWithCoefficients π R q A ≫ stageTrace P R hP q e F δ =
  (N * Fintype.card Γ) • 𝟙 _`.
- `stageTrace_pullback`:
  `stageTrace P R hP q e F δ ≫ cohomologyPullbackWithCoefficients π R q A` is the sum over
  `γ : Γ` of `cohomologyPullbackWithCoefficients (deck P γ) R q` with coefficient map
  `σ_γ^* δ` (transported by `e`), followed by `deckInverseImage P R γ F` and `A`.
- `stageTrace_summand_eq`: one summand of `stageTrace_pullback`, multiplied by `c`, equals
  `c • cohomologyPullbackWithCoefficients σ R q B` for any map `σ` equal to `deck P γ` with
  `σ ≫ π = π` and any coefficient map `B : σ^* G ⟶ G` with
  `c • B = c • (σ^* δ ≫ inverseImageComp ≫ inverseImageCongr ≫ A)`.

The statements about pullbacks assume derived categories for sheaves of `R`-modules on `X` and on
the total scheme and for `R`-modules.

## Proofs

All three proofs first substitute `e` (and `eσ`), so that the `inverseImageCongr` maps become
identities. `pullback_stageTrace`: the coefficient map `A` and the cohomology of `δ` combine by
functoriality to the cohomology of `A ≫ δ = N • 𝟙`, which is `N • 𝟙` by additivity; then
`cohomologyPullback_inverseImageTrace` gives the factor `|Γ|`. `stageTrace_pullback`: the
pullback with coefficients is the plain pullback followed by the map of `A`; naturality of
`cohomologyPullback` (`cohomologyPullback_naturality`) moves the cohomology of `δ` past the deck
pullbacks, and `inverseImageTrace_cohomologyPullback` provides the sum. `stageTrace_summand_eq`:
both sides are `cohomologyPullback` followed by the cohomology of a coefficient map; by additivity
the factor `c` moves inside the coefficient map, where `hB` rewrites `c • B` and the remaining
maps agree after unfolding `deckInverseImage`.
