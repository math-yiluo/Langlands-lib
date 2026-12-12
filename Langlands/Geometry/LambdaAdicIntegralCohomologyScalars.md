# Scalars on the comparison at finite levels

The finite-level map on underlying additive groups commutes with the action
of the integral stage. Multiplication by a scalar is a central endomorphism
of each integral module category. Its image under derived direct image and
cohomology is the action of the same scalar, by the compatibility of direct
image with multiplication by constant sections. Naturality of the
finite-level comparison with respect to multiplication on the étale sheaf
therefore gives a linear cohomology map.

`integralLevelCohomologyMap` packages the resulting maps as a natural
transformation from étale cohomology followed by `stageLift` to integral
direct-image cohomology of `integralLevel`. Its component is an isomorphism
under the hypotheses of `integralLevelCohomologyAddEquiv`, by
`isIso_integralLevelCohomologyMap_app`.
