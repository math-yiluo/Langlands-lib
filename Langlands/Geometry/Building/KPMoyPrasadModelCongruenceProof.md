# Proof of KP Proposition 8.5.16 for the models `𝒢_{x,r}` over `𝒪[F]`

Module `Langlands.Geometry.Building.KPMoyPrasadModelCongruenceProof`.
The theorem is at an arbitrary universe `u`.

## Statement

`moyPrasadModelCongruence : MoyPrasadModelCongruenceStatement` (module
`KPMoyPrasadModelStatements`). Let `F` be a nonarchimedean local field with maximal unramified
extension `K`, `G` a group scheme over `F` with affine structure map,
`P : ParahoricBuildingData G` satisfying the apartment axioms,
`h : P.MinimalCongruentCentralizerOrder`, `t` a special torus with apartment lift `L`, `x` a
point of the apartment of `P` and `r ≥ 0`. Let `M` be a smooth model of `G` over `𝒪[F]` with
`M.baseChangeUnramified.integralPoints = G(K)_{L.e x, r}`. Then for every `n : ℕ+`,
`M.congruenceSubgroupAt n = P.minimalCongruentMoyPrasad h x (r + n)`.

## Implemented proof

Choose a uniformizer `ϖ` of `𝒪[F]` (`IsDiscreteValuationRing.exists_irreducible`).

1. `IntegralModel.integralPoints_congruenceModel`: `M.congruenceSubgroupAt n` is the group of
   integral points of the congruence model `M.congruenceModel ϖ n`.
2. `IntegralModel.integralPoints_eq_comap_baseChangeUnramified` for this congruence model: its
   integral points are the preimage under `rationalExtend : G(F) → G(K)` of the integral points
   of its base change to the integers of `K`.
3. `IntegralModel.baseChangeUnramified_congruenceModel_integralPoints`: these are the `n`-th
   congruence subgroup of `M.baseChangeUnramified`.
4. `M.baseChangeUnramified` is smooth (`IntegralModel.isSmooth_baseChange`) with integral points
   `G(K)_{L.e x, r}`, so `unramifiedMoyPrasadCongruence` (KP Proposition 8.5.16 at constant
   depth over the integers of `K`) identifies its `n`-th congruence subgroup with
   `G(K)_{L.e x, r+n}`.
5. `ApartmentLift.comap_minimalCongruentMoyPrasad_eq` at depth `r + n` identifies the preimage
   of `G(K)_{L.e x, r+n}` under `rationalExtend` with `P.minimalCongruentMoyPrasad h x (r + n)`.

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Proposition 8.5.16 computes the
congruence subgroups of `𝒢_{x,r}` over the integers of `K`. The statement over `𝒪[F]` follows,
as in the proof above, because congruence models commute with the base change to the integers
of `K`, and Proposition 9.8.3(2) gives the `G(F)`-points of `G(K)_{x,r+n}`.
