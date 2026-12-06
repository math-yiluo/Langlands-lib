# Witnesses for regular orbital matching at split charts

`SplitChartRegularOrbitalWitnessStatement` states an existence result for the
data used to evaluate `StableOrbitalMatchingAt` at a regular semisimple
element of a split unramified chart. The ordinary fibre is the stable class
of the element. The twisted fibre consists of the extension points whose
ordered norms are stably conjugate to the element. Each fibre has a finite
family of conjugacy representatives, with twisted conjugacy used on the
extension side.

For each supplied pair of bi-invariant ambient Haar measures that give the
two levels volume one, the proposition asks for an orbital measure profile
on each fibre. Each profile includes a bi-invariant centralizer Haar measure
and a compatible quotient measure at every point. The centralizer Haar
measures in both profiles are associated with a single
`CentralizerTangentVolume`. The algebraic centralizer models are required
to be étale inner forms of a single `QuasiSplitCentralizer`. If the norm
fibre is empty, the extension profile has no pointwise data and the twisted
model and tangent-volume conditions are vacuous.

This proposition packages the existence of the inputs quantified over by
`StableOrbitalMatchingAt`. Pointwise families allow their restrictions to any
sets of conjugacy representatives. Preserving the supplied ambient measures
allows the same existence result to be used when the regular orbital
integrals are evaluated in a semisimple descent argument. The statement
asserts existence of a common tangent volume and leaves its scale as part
of the choice.
