# `Z(F)_r` and the standard Moy–Prasad groups of the ambient group

Module `Langlands.Geometry.Building.KPMinimalCongruentStandardCentralizerComparisonProof`.
All declarations are at an arbitrary universe `u`.

## Main theorem

`minimalCongruentStandardCentralizerComparison :
MinimalCongruentStandardCentralizerComparisonStatement.{u}`, in namespace
`Langlands.Geometry.Building`.

The statement (module `KPMinimalCongruentCentralizerStatements`) says the following. Let `F` be
a nonarchimedean local field, `K = UnramifiedClosure F`, and `P : ParahoricBuildingData G`
building data over `F` that satisfies the apartment axioms, with maximal split torus `S` and
`j : Z → G` the centralizer of `S`. Suppose that for some special torus `t` of the centralizer
building data `P.centralizerParahoricBuilding` and some lift `L : t.ApartmentLift`, the
centralizer torus of `L.buildingData` is weakly induced (KP Definition B.6.2). Let
`tG : P.UnramifiedComparisonTorus` be a special torus of `P`: a closed `F`-subtorus `T → G`
that contains the fixed maximal split torus `S` of `P` (the inclusion `S → G` factors as
`S → T → G`) and whose base change `T_K` is a maximal split torus of `G_K`. Then for every
special-torus lift `LG : tG.ApartmentLift` of the building of `G`, every point `x` of the
apartment of `P` and every `r ≥ 0`,

`Z(F)_r = j⁻¹(ι⁻¹(G(K)_{LG.e x, r}))`,

where `ι = rationalExtend F K G` and `G(K)_{y,r}` is the standard Moy–Prasad group
`LG.buildingData.moyPrasad`, a subgroup of `G(K)` built from the standard filtration of the
centralizer torus `C = Z_{G_K}(T_K)` of `LG.buildingData`.
Here `Z(F)_r` is the subgroup of Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023),
§9.8, built from the minimal congruent torus filtration. By KP Corollary B.10.13, the minimal
congruent filtration of a weakly induced torus is its standard filtration.

## Auxiliary results

- `IsWeaklyInducedTorus.of_iso` in `KPWeaklyInducedTorus` shows that weak inducedness of a torus over `K` is invariant under
  isomorphism. The extension `L/K` stays the same, and `IsInducedTorus.of_iso` is applied to
  the base change of the isomorphism to `L`.
- `ParahoricBuildingData.centralizerLift_isWeaklyInducedTorus`: for special-torus lifts `L` and
  `L'` of the building of `Z`, possibly on different special tori, if the centralizer torus of
  `L.buildingData` is weakly induced, so is that of `L'.buildingData`.

## Proofs

**Independence of the lift for weak inducedness.** The tori `T_K` and `T'_K` of `L` and `L'`
are maximal split tori of the connected reductive group `Z_K`, so `maximalSplitTorusConjugacy`
gives `g ∈ Z(K)` and an isomorphism `e : T_K ≅ T'_K` with `i ≫ innerIso g = e ≫ i'`.
`MaximalUnramified.BuildingData.centralizerComparisonIso` (module
`KPMinimalCongruentMoyPrasadTransport`) turns this into an isomorphism of the centralizers of
`T_K` and `T'_K`, and `IsWeaklyInducedTorus.of_iso` transfers weak inducedness.

**Main theorem.** Let `L'' = LG.centralizerLift` (module `KPCentralizerLeviLift`), a lift of the
building of `Z` on the torus `T` of `LG`. Its building data is a building data of the Levi
`Z_K`, and its centralizer torus is the centralizer torus `C = Z_{G_K}(T_K)` of `LG`, with the
inclusion `C → G_K` factored through `Z_K`. By the previous step, applied to `L` and `L''`, the
centralizer torus of `L''` is weakly induced. `minimalCongruentWeaklyInduced` (module
`TorusFiltration.WeaklyInducedProof`, KP Corollary B.10.13) then says that the minimal
congruent and standard filtrations of this torus are equal. The two Moy–Prasad groups of the
building data of `L''` are `moyPrasadWith` of these filtrations, so they are equal as subgroups
of `Z(K)`:

`Z(K)ᵐᶜ_{L''.e x₀, r} = Z(K)_{L''.e x₀, r}`,

where `x₀ = P.centralizerBuildingPoint`. Now:

- `LG.comap_centralizer_moyPrasad x r` (module `KPCentralizerLeviLift`) is the Levi
  restriction step. It relates the ambient group to the Levi group: the preimage
  `j⁻¹(ι⁻¹(G(K)_{LG.e x, r}))` of the subgroup `G(K)_{LG.e x, r}` of `G(K)` equals the
  preimage in `Z(F)` of the subgroup `Z(K)_{L''.e x₀, r}` of `Z(K)`. By the equality above,
  this is the preimage of `Z(K)ᵐᶜ_{L''.e x₀, r}`, which is
  `P.minimalCongruentCentralizerPointsOfLift L'' r`.
- `minimalCongruentCentralizerIndependence` (module
  `KPMinimalCongruentCentralizerIndependenceProof`) identifies this with `Z(F)_r`.
