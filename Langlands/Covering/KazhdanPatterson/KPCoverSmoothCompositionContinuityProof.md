# Continuity of composites of continued Kazhdan–Patterson intertwiners

`kpCoverSmoothCompositionContinuity` proves
`KPCoverSmoothCompositionContinuityStatement` over a number field of
arbitrary universe. In rank zero the spectral parameter space has one point.

At positive rank the first continued intertwiner has one right finite
level on its regular domain, and its values are sections for the
Weyl-conjugate character. The matching Weyl transform of the inducing
exponent gives a common growth exponent in the fixed-level section
space. Every archimedean enveloping derivative of the first continuation
is jointly continuous in the parameter and the cover point by
`continuous_kpContinuation_envelopingDerivative`. Compactness makes
these derivative estimates uniform on each compact set of cover points,
which gives continuity in the fixed-level topology.

`kpFixedLevelIntertwiningJointEvaluation` supplies a continuous evaluator
for the second continuation at the chosen output point. Composing this
evaluator with the Weyl-transformed parameter and the fixed-level family
gives continuity on the open intersection where both continuations
are regular. Each point in that intersection has the asserted
`ContinuousAt` property for the original composite.
