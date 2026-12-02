# Proof of KP §9.8.2 and Proposition 9.8.3(2) at constant depth

Module `Langlands.Geometry.Building.KPMoyPrasadModelProof`.
The theorem is at an arbitrary universe `u`.

## Statement

`moyPrasadModel : MoyPrasadModelStatement` (module `KPMoyPrasadModelStatements`). Let `F` be a
nonarchimedean local field with maximal unramified extension `K`, `G` a group scheme over `F`
with affine structure map, `P : ParahoricBuildingData G` satisfying the apartment axioms,
`h : P.MinimalCongruentCentralizerOrder`, `t` a special torus with apartment lift `L`, `x` a
point of the apartment of `P` and `r ≥ 0`. There is a model `M` of `G` over `𝒪[F]` which is
smooth, has geometrically connected fibres, has integral points `G(K)_{L.e x, r}`
(`L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r`) over the integers
of `K`, and has integral points `P_{x,r} = P.minimalCongruentMoyPrasad h x r` over `𝒪[F]`.

## Implemented proof

`exists_minimalCongruentMoyPrasadModel` (module `KPMoyPrasadModelDescent`) applied to `L`, `x`
and `r` gives a smooth model `M` over `𝒪[F]` with geometrically connected fibres and
`M.baseChangeUnramified.integralPoints = G(K)_{L.e x, r}`. For the points over `𝒪[F]`,
`IntegralModel.integralPoints_eq_comap_baseChangeUnramified` writes `M.integralPoints` as the
preimage of `M.baseChangeUnramified.integralPoints` under the extension of scalars
`rationalExtend : G(F) → G(K)`; this preimage of `G(K)_{L.e x, r}` is `P_{x,r}` by
`ApartmentLift.comap_minimalCongruentMoyPrasad_eq` (KP Proposition 9.8.3(2) for the minimal
congruent filtration), which uses the apartment axioms and `h`.

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), §9.8.2 constructs `𝒢_{x,r}` over
`𝒪[F]` by descent of the model over the integers of `K`, and Proposition 9.8.3(2) identifies
its `𝒪[F]`-points with `G(F)_{x,r}`. The proof follows this route, at the constant concave
function `r`.
