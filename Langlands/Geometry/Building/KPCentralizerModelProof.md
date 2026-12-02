# Proof of KP 13.3.3: the centralizer models `𝒵_r`

Module `Langlands.Geometry.Building.KPCentralizerModelProof`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field with maximal unramified extension `K`, `G` a group scheme
over `F` with affine structure map and `P : ParahoricBuildingData G`, with maximal split torus
`S` and centralizer `j = P.centralizer.j : Z → G` of `S`. `j_K : Z_K → G_K` is its base change
to `K`, and `Z(K)`, `G(K)` are the `K`-points. `PZ = P.centralizerParahoricBuilding` is the
building data of `(Z, S)` and `x₀ = P.centralizerBuildingPoint` the point of its apartment
(module `KPMinimalCongruentCentralizer`); `P.centralizerUnramifiedApartmentLift` is a chosen
special-torus apartment lift of `PZ`, and `Z(F)_r = P.minimalCongruentCentralizerPoints r`.
For a special-torus lift `L` of `P`, `L.centralizerLift` (module `KPCentralizerLeviLift`) is the
lift of `PZ` whose building data are the Levi restriction of `L.buildingData` to `Z_K`.
For a lift `L` of `P` (or of `PZ`), a point `y` and `r ≥ 0`, `G(K)_{L.e y, r}` denotes
`L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r`.

## Statements

- `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift.comap_centralizerBaseChange_minimalCongruentMoyPrasad`:
  for a lift `L` of `P`, a point `y` of the apartment of `P` and `r ≥ 0`, the preimage of
  `G(K)_{L.e y, r}` under `j_K : Z(K) → G(K)` is the group `Z(K)_{x₀, r}` of the lift
  `L.centralizerLift` at `L.centralizerLift.e x₀`.
- `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift.comap_centralizerBaseChange_minimalCongruentMoyPrasad_eq`:
  the same preimage is the group `Z(K)_{x₀, r}` of the chosen lift
  `P.centralizerUnramifiedApartmentLift` at its point `x₀`.
- `centralizerModel : CentralizerModelStatement` (module `KPMoyPrasadModelStatements`): for
  every `r ≥ 0` there is a model `𝒵_r` of `Z` over `𝒪[F]` which is smooth, has geometrically
  connected fibres, has integral points `Z(K)_{x₀, r}` (chosen lift) over the integers of `K`
  and `Z(F)_r` over `𝒪[F]`, and such that for every special torus `t` of `P`, every lift
  `L : t.ApartmentLift` and every point `x` of the apartment of `P`, the image under `j_K` of
  its integral points over the integers of `K` is `j_K(Z(K)) ⊓ G(K)_{L.e x, r}`.

None of these needs the apartment axioms for `P`.

## Implemented proof

- First identity. `MaximalUnramified.BuildingData.comap_moyPrasadWith_eq_leviBuildingData_of_val`
  (module `KPLeviRestrictedBuildingData`) is applied to `L.buildingData`, the cocharacter
  `t.leviCocharacter P.genericCocharacter` (whose centralizer in `G_K` is represented by `j_K`,
  `isRepresentedBy_dynamicCentralizer_leviCocharacter`), the factorization of the torus of `t`
  through `Z_K` (`toCentralizer_upstairsInclusion_comp`), the minimal congruent torus filtration
  of `L.buildingData`, and the points `L.e y` and `L.centralizerLift.e x₀`, whose root functions
  are related by Levi restriction (`centralizerLift_e_val`). Its hypothesis, the Levi
  intersection for `G(K)_{L.e y, r}`, is `minimalCongruentMoyPrasad_leviIntersection` (KP Lemma
  8.5.19). The conclusion is the first identity: the building data of `L.centralizerLift` are
  those Levi building data, with the same torus filtration.
- Second identity. The lifts `L.centralizerLift` and `P.centralizerUnramifiedApartmentLift`
  present the same point of the building of `Z_K` at `x₀` (`centralizerLift_isSameBuildingPoint`),
  so they give the same group (`minimalCongruentMoyPrasadApartmentIndependence`, KP Propositions
  7.3.17 and 7.6.4).
- The model. `exists_minimalCongruentMoyPrasadModel` (module `KPMoyPrasadModelDescent`), applied
  to the chosen lift of `PZ`, the point `x₀` and `r`, gives a smooth model `𝒵_r` of `Z` over
  `𝒪[F]` with geometrically connected fibres and integral points `Z(K)_{x₀, r}` over the integers
  of `K`. Its integral points over `𝒪[F]` are the preimage of these under
  `rationalExtend : Z(F) → Z(K)` (`IntegralModel.integralPoints_eq_comap_baseChangeUnramified`),
  which is `Z(F)_r` by the definition of `minimalCongruentCentralizerPoints`. For the last
  clause, the integral points over the integers of `K` are the preimage of `G(K)_{L.e x, r}` by
  the second identity, and the image of a preimage is `j_K(Z(K)) ⊓ G(K)_{L.e x, r}`
  (`Subgroup.map_comap_eq`).

## Relation to the source

In Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), 13.3.3, `𝒵_r` is the
fixed-point subgroup scheme of the action of the standard model of `S` on `𝒢_{x,r}`
(Proposition 9.8.3), with generic fibre `Z`; the proof of Proposition 9.8.3 computes its points
over the integers of `K` as `Z(K) ∩ G(K)_{x,r} = Z(K)_{x,r}` by Lemma 8.5.19. The proof here
does not use the fixed-point scheme: it constructs `𝒵_r` as the descent of the model of KP
Theorem 8.5.2 for `Z_K` at the point `x₀` of its building, and proves
`Z(K) ∩ G(K)_{x,r} = Z(K)_{x₀,r}` from Lemma 8.5.19 and the independence of the lift. The
resulting points over the integers of `K` and over `𝒪[F]` are those of the statement.
