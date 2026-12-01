# The double-root condition for `Z(F)_r`

Module `Langlands.Geometry.Building.KPMinimalCongruentCentralizerDoubleRootProof`.

## Main theorem

`minimalCongruentCentralizerDoubleRoot : MinimalCongruentCentralizerDoubleRootStatement.{u}`,
in namespace `Langlands.Geometry.Building`, at an arbitrary universe `u`.

The statement (module `KPMinimalCongruentCentralizerStatements`) says the following. Let `F` be
a nonarchimedean local field and `P : ParahoricBuildingData G` building data over `F` that
satisfies the apartment axioms. Let `h : P.MinimalCongruentCentralizerOrder`. Then the
centralizer filtration `P.minimalCongruentCentralizerFiltration h` is double-root commutator
friendly (`IsDoubleRootCommutatorFriendly`). This is the sharper positive-depth bound for the
centralizer component of pairs involving a double root, the hypothesis of the double-root forms
of Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Proposition 13.2.5(1), (2) and
(4). Here `Z(F)_r` is the subgroup of KP §9.8 built from the minimal congruent torus filtration
(module `KPMinimalCongruentCentralizer`).

## Proof

`exists_rationalMoyPrasadFamily_minimalCongruent` (module `KPMinimalCongruentRationalFamily`)
gives a rational Moy–Prasad family `Q` (the groups `G(F) ∩ G(K)ᵐᶜ_{x,r}` of a special-torus
lift of the building of `G`, `K = F^ur`) and a base point `x₀` with
`hQ.centralizerFiltration x₀ = P.minimalCongruentCentralizerFiltration h`. The double-root
condition for the centralizer filtration of a rational Moy–Prasad family is
`IsRationalMoyPrasadFamily.isDoubleRootCommutatorFriendly` (module `KPRationalMoyPrasadFamily`).
