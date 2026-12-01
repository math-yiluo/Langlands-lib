# The filtration axioms for `Z(F)_r`

Module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerAxiomsProof`.

## Main theorem

`minimalCongruentCentralizerAxioms : MinimalCongruentCentralizerAxiomsStatement.{u}`,
in namespace `Langlands.Geometry.Building`, at an arbitrary universe `u`.

The statement (module `KPMinimalCongruentCentralizerStatements`) says the following. Let `F` be
a nonarchimedean local field and `P : ParahoricBuildingData G` building data over `F` that
satisfies the apartment axioms (`P.SatisfiesApartmentAxioms`). Let
`h : P.MinimalCongruentCentralizerOrder` state that `r ↦ Z(F)_r` is antitone and separated.
Then the centralizer filtration `P.minimalCongruentCentralizerFiltration h` satisfies the
filtration axioms (`SatisfiesFiltrationAxioms`: commutator friendliness, normalizer stability,
commutator filtration and root compatibility). Here `Z(F)_r` is the subgroup of Kaletha–Prasad,
*Bruhat–Tits theory: a new approach* (2023), §9.8, built from the minimal congruent torus
filtration (module `KPMinimalCongruentCentralizer`).

## Proof

`exists_rationalMoyPrasadFamily_minimalCongruent` (module `KPMinimalCongruentRationalFamily`)
gives a rational Moy–Prasad family `Q` (the groups `G(F) ∩ G(K)ᵐᶜ_{x,r}` of a special-torus
lift of the building of `G`, `K = F^ur`) and a base point `x₀` with
`hQ.centralizerFiltration x₀ = P.minimalCongruentCentralizerFiltration h`. The filtration axioms
for the centralizer filtration of a rational Moy–Prasad family are
`IsRationalMoyPrasadFamily.satisfiesFiltrationAxioms` (module `KPRationalMoyPrasadFamily`).
