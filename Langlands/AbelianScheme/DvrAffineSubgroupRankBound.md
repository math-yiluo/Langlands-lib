# A lower bound on the special affine rank

`Langlands.AbelianScheme.DvrAffineSubgroupRankBoundStatement` concerns a
separated group scheme `G` of finite type over a discrete valuation ring `R`
with fraction field `K`. Suppose that `H` is a closed affine subgroup of
`G_K` and that `H` becomes smooth of relative dimension `d` over a field
extension `L` of `K`. For a geometric point `s` of `Spec R`, take any
homomorphism from `G_s` to an abelian variety whose kernel is smooth of
dimension `t`. The assertion is `d ≤ t`.

This is an internal specialization step for the affine rank in
`ChevalleyRankSemicontinuityStatement`. Applied to a model of the generic
geometric Chevalley kernel, with the geometric special Chevalley quotient
as homomorphism, it bounds the generic affine rank by the special one. The
formulation allows testing smooth dimension over the extension where the
kernel is given. Neither smoothness of the schematic closure nor connectedness
of its special fibre is assumed. The intended comparison uses the affine
schematic closure provided by `GenericSubgroupClosure` and the DVR affineness
criterion `DvrGenericAffinenessStatement`, then local fibre dimension on the
reduced neutral component of the geometric fibre.
