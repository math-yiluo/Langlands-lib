# Recovering a quotient mass from a tube coefficient

`HasTubeMass μ ν n p₀ sectionMap q v w x` expresses the following relation.
For some positive finite scale $s$, the mass $x$ equals $vs$ and a tube
chart for the indicated section, base point and observation has volume
coefficient $2^n (w/s)$ with respect to the two measures. The ratio is
converted from the extended nonnegative reals to the reals. For positive
finite $w$, a locally compact Hausdorff parameter space and regular parameter
measure positive on open sets, `HasTubeMass.unique` determines $x$ from
the remaining data. Indeed `HasTubeVolume.eq` identifies the two positive
coefficients, so cancellation determines $s$ itself.

For a frame adjoint and a diagonal chart, `IsFrameAdjoint.HasFinitePlaneMass`
asks for an orbit rectangle over the finite adeles. Its contribution $w$
is the product of the stabilizer mass pulled back to the frame line group
and the orbit mass in the given fiber measure. Both factors must be finite.

`IsWeightedGramChart.hasTubeMass` applies this relation to a nonempty
common diagonal over a rational division algebra with involution of the
second kind. It assumes a normalized plane family at the indicated rational
level, a normalized real exponential ball limit and a finite rectangle.
`IsNormalizedPlaneFamily.exists_massScale` supplies the quotient scale for
the product measures. `IsFrameAdjoint.planeProduct_tube` splits the
stabilizer measure on the real exponential image times the finite slice
using the two factors of the line equivalence. The volume formula then
follows from `HasUniformOrbitScale.tubeVolume` with the real orbit chart
and transverse estimate of `HermitianRealPlaneTube`. The ambient measure
in the tube formula is real Haar measure multiplied by the finite ambient
mass of the rectangle. The parameter measure is the product of the three
real measures of the normalized family.
