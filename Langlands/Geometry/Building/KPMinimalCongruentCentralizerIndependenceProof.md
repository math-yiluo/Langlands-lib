# Independence of the special-torus lift for `Z(F)_r`

Module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerIndependenceProof`.

## Main theorem

`minimalCongruentCentralizerIndependence : MinimalCongruentCentralizerIndependenceStatement.{u}`,
in namespace `Langlands.Geometry.Building`, at an arbitrary universe `u`.

The statement (module `KPMinimalCongruentCentralizerStatements`) is the following. Let `F` be
a nonarchimedean local field, `K = UnramifiedClosure F`, and `P : ParahoricBuildingData G`
building data over `F` with maximal split torus `S` and centralizer `Z = Z_G(S)`. For every
special torus `t` of the centralizer building data and every lift `L : t.ApartmentLift`, and
every `r ≥ 0`,

`P.minimalCongruentCentralizerPointsOfLift L r = P.minimalCongruentCentralizerPoints r`.

Here `P.minimalCongruentCentralizerPointsOfLift L r` is the preimage in `Z(F)` of the minimal
congruent Moy–Prasad group `Z(K)ᵐᶜ_{L.e x₀, r}` of `L.buildingData` at the point `L.e x₀`
(`x₀ = P.centralizerBuildingPoint`), and `P.minimalCongruentCentralizerPoints r` is the same
construction for the lift `P.centralizerUnramifiedApartmentLift.2` chosen in the module
`KPMinimalCongruentCentralizer`. So the subgroup `Z(F)_r` of Kaletha–Prasad, *Bruhat–Tits
theory: a new approach* (2023), §9.8, built from the minimal congruent torus filtration, does
not depend on the special torus and lift used to compute it.

## Proof

After unfolding both sides to preimages under `rationalExtend F K Z`, it suffices that the
two groups over `K` agree:

`L.buildingData.minimalCongruentMoyPrasad _ (L.e x₀) r =
  L₀.buildingData.minimalCongruentMoyPrasad _ (L₀.e x₀) r`,

where `L₀ = P.centralizerUnramifiedApartmentLift.2`. By
`ParahoricBuildingData.centralizerLift_isSameBuildingPoint` (module
`KPCentralizerApartmentLiftComparison`), the points `L.e x₀` and `L₀.e x₀` satisfy
`IsSameBuildingPoint`. (In each lift, the image of `L.e x₀` is the only `Gal(K/F)`-fixed
point of the reduced building, and a comparison of the two lifts along a conjugation of their
tori over `K` is Galois equivariant.) Apartment independence, `minimalCongruentMoyPrasadApartmentIndependence` (module
`KPMinimalCongruentMoyPrasadApartmentIndependenceProof`, the minimal congruent form of KP
Propositions 7.3.17 and 7.6.4), applied with the torus-centralizer facts
`L.centralizer_isTorus` and `L₀.centralizer_isTorus`, then gives the equality.
