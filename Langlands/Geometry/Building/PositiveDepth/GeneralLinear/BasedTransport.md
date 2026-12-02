# Positive-depth groups under based transport of parahoric-building data

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinear.BasedTransport`, namespace
`Langlands.Geometry.Building.GeneralLinearPositiveDepth`.

Let `P : ParahoricBuildingData G` over a nonarchimedean local field, `f : G ≅ H`,
`σ : P.S ≅ S` and `h : P.i ≫ f = σ ≫ j`. The Library's `ParahoricBuildingData.basedTransport`
gives data `P' = P.basedTransport σ f h` of `H` with torus `j`, and
`A = P.basedApartmentEquiv σ f h` identifies the apartments. `P_{x,r}` and `P_{x,r+}` are
`positiveDepthGroup` and `positiveDepthGroupPlus` of
[`PositiveDepth.Definitions`](../Definitions.md).

## Declarations

- `positiveDepthGroup_eq_sup`: `P_{x,r}` is the join of the image of `Z(F)_r` and the
  `U_{a,x,r}`, `a` a relative root (definition of `CentralizerFiltration.moyPrasad` and
  `sharpFiltration_eq_iSup`).
- `positiveDepthGroupPlus_eq_iSup`: `P_{x,r+} = ⨆_{s > r} P_{x,s}` (definition).
- `ncard_transportedRoots`: for an affine equivalence `e`, the number of transported functions
  `ψ ∘ e⁻¹` whose value at `e x` satisfies a predicate equals the number of `ψ` whose value at
  `x` satisfies it (`AffineRootSystem.affineFunctionalTransport` is injective).
- `map_filtration_basedTransport`: `f` maps `U_{a,x,r}` onto `U_{σ(a), A x, r}`
  (`rootFiltration_transport_iff`).
- `minimalCongruentCentralizerPoints_basedTransport`: if the centralizer `Z` of `P` is a torus,
  `P'` has the same `Z(F)_r`. The centralizer of `P'` is the same group scheme `Z`
  (`CentralizerDatum.basedTransport_Z`), and for a torus both filtrations are
  `minimalCongruentBasePoints` of `Z` (`minimalCongruentCentralizerPoints_eq_basePoints`), which
  depends only on `Z`.
- `map_positiveDepthGroup_basedTransport`: **transport of `P_{x,r}`.** If `Z` is a torus, `f`
  maps `P_{x,r}` onto `P'_{A x, r}`. The torus part is carried by
  `DatumTransport.subgroup_map_comp`, since the centralizer inclusion of `P'` is that of `P`
  followed by `f` (`CentralizerDatum.basedTransport_j`); the root parts match through the
  bijection of relative roots `σ` (`relativeRoots_image_of_transport`).

The hypothesis that `Z` is a torus is used only to identify the two filtrations `Z(F)_r`, which
are defined through chosen lifts to the maximal unramified extension.
