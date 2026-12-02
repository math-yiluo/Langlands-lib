# Smoothness of the relative Picard sheaf of a proper family of curves

`Langlands.AlgebraicGeometry.Picard.CurvePicardSmoothAtlasStatement`
concerns a proper morphism \(f\colon X\to S\) to a locally noetherian scheme.
For each field-valued point of \(S\), the underlying space of the fibre
has Krull dimension at most one. Two hypotheses concern the relative
line-bundle groupoid. It has a smooth surjective scheme atlas locally
of finite type over \(S\), and every line bundle over a test scheme has
a smooth relative automorphism scheme on that test slice.

The conclusion gives an étale surjective scheme atlas
\(U\to\operatorname{Pic}_{X/S}\) for the fppf sheaf `picardFunctor f`.
The structure morphism \(U\to S\) is smooth.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.4, Proposition 2
(printed p. 232, PDF p. 239) gives formal smoothness of the Picard functor
of a proper flat relative curve of finite presentation. The dimension
bound kills the degree-two obstruction to lifting line bundles.
The hypotheses here supply the geometric presentation separately.
Over a locally noetherian base the same vanishing applies on Artinian
tests, whose relative schemes have the topology of their residue fibres.
Smoothness then passes from the finite type stack charts to the étale
Picard atlas.
