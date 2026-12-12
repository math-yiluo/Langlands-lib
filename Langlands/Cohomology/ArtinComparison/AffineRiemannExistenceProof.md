# Riemann existence for smooth affine complex schemes

`affineRiemannExistence` proves `AffineRiemannExistenceStatement`. Let `X` be a smooth
affine scheme over `ℂ`. Every surjective covering of `X(ℂ)` with finite fibres is
the space of complex points of a finite étale `X`-scheme, up to homeomorphism
commuting with the maps to `X(ℂ)`. This is the essential surjectivity assertion of
SGA 1, Exposé XII, Théorème 5.1 in the smooth affine case. The compactification and
extension argument is in step c) of its proof (printed pp. 251 and 253).
[SGA 1](https://arxiv.org/abs/math/0206203v2)

`smoothAffineNormalCrossingsCompactification` supplies a smooth proper
compactification with strict normal crossings boundary.
`affineRiemannExistence_of_normalCrossings` reduces the assertion to coverings
of that boundary's complement.
`normalCrossingsComplementRiemannExistence_of_boundedFunctions` combines
two results on this complement. First, `normalCrossingsLocallyFreeBoundedFunctions`
gives local freeness of the algebra of holomorphic functions on the covering
that are locally bounded over the compactification. Second,
`locallyFreeBoundedFunctionsAlgebraization_of_properGAGA` applies
`properFiniteLocallyFreeGAGA` to algebraize this analytic algebra.
The resulting finite flat morphism restricts to a finite étale morphism over
`X` because its fibres at complex points there are split. The comparison
identifies its complex points over `X` with the original covering by a
homeomorphism over `X(ℂ)`.
