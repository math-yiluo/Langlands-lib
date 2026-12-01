# Unramified descent of the minimal congruent Moy–Prasad groups

Module `Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescentProof`.

## Main theorem

`minimalCongruentMoyPrasadDescent : MinimalCongruentMoyPrasadDescentStatement.{u}`, in namespace
`Langlands.Geometry.Building`, at an arbitrary universe `u`.

The statement (module `KPMinimalCongruentMoyPrasadDescentStatement`) is KP Remark 13.2.3 and
Proposition 9.8.3(2) at finite depths for the minimal congruent torus filtration (Kaletha–Prasad,
*Bruhat–Tits theory: a new approach*, 2023). Let `F` be a nonarchimedean local field,
`K = F^ur`, `P : ParahoricBuildingData G` building data over `F` satisfying the apartment axioms,
`h : P.MinimalCongruentCentralizerOrder`, `L` a special-torus apartment lift of `P`, `x` a point of
the apartment and `r ≥ 0`. For `Q = G(K)ᵐᶜ_{e x, r}` (the minimal congruent Moy–Prasad group of
`L.buildingData`):

1. every `σ ∈ Aut(K/F)` satisfies `σ(Q) = Q` under coefficient conjugation;
2. the image of `P_{x,r} = P.minimalCongruentMoyPrasad h x r` under `G(F) → G(K)` is the subgroup
   of points of `Q` fixed by `Aut(K/F)`.

## Proof

Clause 1 is `map_rationalConjugate_minimalCongruentMoyPrasad` (module
`KPMinimalCongruentMoyPrasadGaloisInvariance`). Clause 2 is `map_minimalCongruentMoyPrasad_eq`
(module `KPMinimalCongruentMoyPrasadDescent`), which rests on the depth-zero descent
(`KPUnramifiedLiftParahoricDescent`), the chamber shift (`KPUnramifiedLiftChamberShift`), the
chamber Iwahori decomposition over `F` and the Iwahori factorization of `G(K)ᵐᶜ_{e x, r}`.
