# Real Schwartz tests for an extended Hermitian space

`BlockChartTest` extends the construction of `ChartTest` in
`HermitianSmoothTest` to a free coordinate in a real normed vector space
$E$ independent of the real algebra $A$ of the two plane coordinates.
It consists of smooth compactly supported factors for the free coordinate,
the unit coordinate, the skew coordinate and the level. The unit factor is
supported inside the units and the level factor takes value one at zero.

For finite-dimensional spaces, `exists_normalized_bump_along` produces
factors whose product on $E$, the skew subspace and the unit group has
iterated integral one for the specified Haar measures. The level cutoff
is obtained from a smooth real bump by complexification. Substituting the
hyperbolic value and skew coordinate gives `BlockChartTest.onSpace`.
It vanishes when the middle coordinate is singular. For a smooth diagonal
value map it is smooth by composition. Its support lies in the continuous
image of the product of the compact supports in the four coordinates,
since `hyperbolicLast_value_skew` recovers the last coordinate on the
unit patch. This gives a Schwartz test on the whole space.

For the extended diagonal form, `realPlaneAction` dilates the argument,
multiplies by the normalizing power of the dilation and modulates by a
character of the Hermitian value. `realPlaneIntegral` evaluates a test on
the hyperbolic chart at a rational level. Symmetry of the diagonal block
ensures that the modulating factor is constant on the chart.
`planeChartSum_eq_action_series` follows by factoring this character out
of the three integrals.

`mass_eq_of_bounded_planeDiscrepancy` applies `mass_eq_of_planeChartSum`
when a functional has the weighted expansion on continuous compactly
supported functions vanishing on the singular locus, and is uniformly
bounded on all positive dilations and real modulations of each Schwartz
function. The normalized test has the required vanishing even after this
action, so its expansion gives precisely the bound on the chart sum.
The conclusion concerns levels whose finite measure is finite on the
compact open test set and whose support meets that set.
