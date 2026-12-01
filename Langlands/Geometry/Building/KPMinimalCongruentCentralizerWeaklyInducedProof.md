# The weakly induced comparison for `Z(F)_r`

Module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerWeaklyInducedProof`.
Both declarations are at an arbitrary universe `u`.

## Main theorem

`minimalCongruentCentralizerWeaklyInduced : MinimalCongruentCentralizerWeaklyInducedStatement.{u}`,
in namespace `Langlands.Geometry.Building`.

The statement (module `KPMinimalCongruentCentralizerStatements`) is the following. Let `F` be
a nonarchimedean local field, `K = UnramifiedClosure F`, and `P : ParahoricBuildingData G`
building data over `F` with maximal split torus `S` and centralizer `Z = Z_G(S)`. Let `t` be a
special torus of the centralizer building data and `L : t.ApartmentLift` a lift whose
centralizer torus `L.buildingData.centralizerTorus L.centralizer_isTorus` is weakly induced
(`IsWeaklyInducedTorus F`, KP Definition B.6.2 over `K`). Then for every `r ≥ 0`

`P.minimalCongruentCentralizerPoints r =
  (L.buildingData.moyPrasad L.centralizer_isTorus (L.e x₀) r).comap (rationalExtend F K Z)`,

where `x₀ = P.centralizerBuildingPoint`. The left side is the subgroup `Z(F)_r` of
Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), §9.8, built from the minimal
congruent torus filtration. The right side is the preimage in `Z(F)` of the standard group
`Z(K)_{x,r}` (KP Definition 7.3.3 at the constant function `r`, with torus term the standard
filtration `localTorusFiltration`) of the lift `L` at the point `L.e x₀`. This comparison follows by
applying KP Corollary B.10.13 to the torus term in the construction of KP §9.8.

## Auxiliary result

`MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_eq_moyPrasad_of_weaklyInduced`: for
building data `B` over `K` whose centralizer `Z = B.centralizer.Z` is a torus with
`B.centralizerTorus hT` weakly induced, `B.minimalCongruentMoyPrasad hT x r = B.moyPrasad hT x r`
for every apartment point `x` and every `r ≥ 0`.

## Proofs

**Auxiliary result.** Both groups are `moyPrasadWith` of a torus family: the minimal congruent
group uses `B.minimalCongruentTorusFiltration hT`, which is
`minimalCongruentPoints F (B.centralizerTorus hT) hT`, and the standard group uses
`B.centralizerTorusFiltration hT`, which is `localTorusFiltration F (B.centralizerTorus hT) hT`.
By `minimalCongruentWeaklyInduced` (module `TorusFiltration.WeaklyInducedProof`, KP Corollary
B.10.13), these two families agree at every depth `r` for a weakly induced torus. After
unfolding `moyPrasadWith`, the two groups have the same torus term and the same root term, so
they are equal.

**Main theorem.** By independence of the lift, `minimalCongruentCentralizerIndependence`
(module `KPMinimalCongruentCentralizerIndependenceProof`), `Z(F)_r` equals
`P.minimalCongruentCentralizerPointsOfLift L r`, the preimage under `rationalExtend F K Z` of
`L.buildingData.minimalCongruentMoyPrasad _ (L.e x₀) r`. The auxiliary result, applied to
`L.buildingData` with the weak inducedness hypothesis, replaces this group by
`L.buildingData.moyPrasad _ (L.e x₀) r`.
