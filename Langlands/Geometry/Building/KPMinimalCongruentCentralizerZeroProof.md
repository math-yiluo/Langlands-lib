# The minimal congruent centralizer filtration at depth zero

Module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerZeroProof`.

The theorem `minimalCongruentCentralizerZero` proves exactly
`MinimalCongruentCentralizerZeroStatement.{u}` at an arbitrary universe `u`: for parahoric
building data `P` of a group `G` over a nonarchimedean local field `F`, the depth-zero
term `P.minimalCongruentCentralizerPoints 0` of the filtration `Z(F)_r` of Kaletha–Prasad,
*Bruhat–Tits theory: a new approach* (2023), §9.8, built from the minimal congruent torus
filtration, is the subgroup `P.centralizerZero = Z(F)^0` (KP Lemma 9.8.1 at depth zero).

## Proof

The proof applies the Library theorem
`ParahoricBuildingData.minimalCongruentCentralizerPoints_zero` (module
`KPMinimalCongruentCentralizer`). That theorem holds for every special-torus lift `L` of the
building of `Z`: at depth zero the minimal congruent torus term over `K = UnramifiedClosure F`
equals the standard one, both being the integral points of the connected Néron model
(`MaximalUnramified.BuildingData.minimalCongruentMoyPrasad_zero`), and the preimage in
`Z(F)` of the standard depth-zero group is `Z(F)^0` by `unramifiedComparisonZeroField`.
