# Descent of the models `𝒢_{x,r}` to the integers of `F`

Module `Langlands.Geometry.Building.KPMoyPrasadModelDescent`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F = UnramifiedClosure F` its maximal
unramified extension and `𝒪_K = fixedFieldIntegers F` the integers of `K`. `G` is a group scheme
over `F` with affine structure map. `P : ParahoricBuildingData G` is building data of `G`,
`t : P.UnramifiedComparisonTorus` a special torus and `L : t.ApartmentLift` an apartment lift
to `K` (module `KPUnramifiedApartmentLift`): building data `L.buildingData` of `G_K` whose
centralizer is a torus (`L.centralizer_isTorus`), and a map `L.e` from the apartment of `P` to
its apartment. For a point `y` of the apartment of `P` and `r ≥ 0`, `G(K)_{L.e y, r}` is the
subgroup `L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r` of `G(K)`.
For a model `M` of `G` over `𝒪[F]`, `M.baseChangeUnramified` is its base change to `𝒪_K`, a
model of `G_K`.

## Statements

- `IntegralModel.hasGeometricallyConnectedFibres_of_unramified_iso`: let `M` be a model of `G`
  over `𝒪[F]` and `N` a model of `G_K` over `𝒪_K`. If `N` has geometrically connected fibres
  and there is an isomorphism `e : M.baseChangeUnramified ≅ N` of models over the identity of
  `G_K`, then `M` has geometrically connected fibres.
- `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift.exists_minimalCongruentMoyPrasadModel`:
  for every point `y` of the apartment of `P` and every `r ≥ 0` there is a model `M` of `G`
  over `𝒪[F]` which is smooth, has geometrically connected fibres, and satisfies
  `M.baseChangeUnramified.integralPoints = G(K)_{L.e y, r}`.

No hypothesis on `P` (such as the apartment axioms) is needed.

## Implemented proof

- Connectedness. `HasGeometricallyConnectedFibres` is `GeometricallyConnected` for the structure
  morphism. The isomorphism `e` gives an isomorphism of the underlying schemes over `𝒪_K`, and
  `GeometricallyConnected` respects isomorphisms
  (`MorphismProperty.cancel_left_of_respectsIso`), so the structure morphism of
  `M.baseChangeUnramified`, the pullback of that of `M` along `Spec 𝒪_K → Spec 𝒪[F]`, is
  geometrically connected. This map of spectra is surjective (first component of
  `valuationInteger_fpqc`), and geometric connectedness descends along surjective base change
  (`Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_baseChange`).
- Model. `unramifiedMoyPrasadModel` (KP Theorem 8.5.2 at constant depth for building data over
  `K` with torus centralizer) applied to `L.buildingData`, `L.centralizer_isTorus`, the point
  `L.e y` and `r` gives a smooth model `M'` of `G_K` over `𝒪_K` with geometrically connected
  fibres and `M'.integralPoints = G(K)_{L.e y, r}`. This group is stable under coefficient
  conjugation by every `σ ∈ Aut(K/F)` (`map_rationalConjugate_minimalCongruentMoyPrasad`,
  KP Remark 13.2.3). So `IntegralModel.unramifiedSmoothModelDescent` (KP Fact 2.10.16) gives a
  smooth model `M` of `G` over `𝒪[F]` with an isomorphism `e : M.baseChangeUnramified ≅ M'` over
  the identity of `G_K`. Isomorphic models over the identity have the same integral points
  (`IntegralModel.Iso.integralPoints_eq`), and the first statement transfers connectedness
  from `M'` to `M`.

## Relation to the source

This is the descent step of Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), §9.8.2:
the model of `G_K` attached to `L.e y` and `r` over the integers of `K` is `Gal(K/F)`-stable and
descends to `𝒪[F]` by Fact 2.10.16. The connectedness of the fibres of the descended model is
deduced here from that of the model over `𝒪_K` by descent along the surjection
`Spec 𝒪_K → Spec 𝒪[F]`.
