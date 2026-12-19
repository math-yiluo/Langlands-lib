# The inclusion of the connected centralizer

For a point `P : CentralizerPoint T i j` as in
[CentralizerModel](CentralizerModel.md), `Langlands.Endoscopy.Weighted.CentralizerPoint.mono_incl`
proves `Mono P.incl.hom.hom`: the inclusion of the connected centralizer
$D = G_\eta$ in $G$ is a monomorphism of schemes over $F$.

The inclusion is the composite of `identityComponentι P.fixed` and `P.fix`.
The first map is an open immersion, hence a monomorphism by
`IdentityComponent.mono_hom_hom`. The second is a monomorphism because
it represents the fixed-point subgroup (`P.represents.1`).
