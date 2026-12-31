# Descent from twisted convolution kernels to Lie algebra Fourier estimates

`TraceCriterion.LocalDensityDescent` states an internal reduction of `TraceCriterion.AdmissibleLocalDensity` to two inputs of different kinds.

* `Endoscopy.Generic.SemisimpleTwistedChartStatement` provides the linear and geometric data of an adapted compact neighborhood at a twisted semisimple point. In particular it prescribes a product formula for Haar measure, identities for averaging the moving coordinate, transport of fibers by inner actions, and uniform control of small right translations.
* `Endoscopy.LieTrace.ConicGermDensityStatement` gives a density near zero for distributions on Lie algebras with central radical, under local inner symmetries and vanishing on contracted Fourier transforms of lattice cosets away from the cone described by rational triples.

The conclusion concerns a distribution on the rational points in a source space with an admissible character. Its transformation law is scalar covariance under twisted conjugation. For some compact open subgroup $K$, the distribution must annihilate each test whose convolution with every left translate of the indicator of $K$ vanishes. The conclusion gives, near every point with semisimple twisted adjoint differential, agreement on supported tests with an integrable density for the given group Haar measure.

The motivation is to isolate the transfer of the two hypotheses on group tests to the symmetries and Fourier condition on transverse tests. This implication takes both input statements as hypotheses.
