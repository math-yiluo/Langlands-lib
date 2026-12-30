# The one-test criterion for regular orbital integrals

`OrbitalsReductionStatement` identifies the precise estimate needed for
[`OrbitalsStatement`](Orbitals.md). That statement combines convergence,
invariance, local constancy at regular semisimple points, compact support on
Cartans after zero extension and a uniform bound over the regular semisimple
locus for each test. The criterion is
[`OrbitalOriginBoundStatement`](OrbitalOriginBound.md). For each regular
centralizer, the normalized orbital integrals of the characteristic function
of some compact open neighbourhood of zero must be bounded near zero on
regular semisimple elements with this centralizer.

The equivalence concerns the two universal assertions in the same universe.
Both use the same characteristic-zero nonarchimedean local fields, connected
reductive groups and kernels with coherent measures. The criterion only asks
for one neighbourhood test for each choice of the data and centralizer.

The forward direction is suggested by specializing the bound in
`OrbitalsStatement`. The converse is motivated by the dilation reduction in
`OrbitalDilationStatement`, the finite set of Cartan representatives in
`CartansStatement`, and the convergence and variation theorems for `Kernel.J`.
This internal statement leaves the estimate at zero as a separate question.
