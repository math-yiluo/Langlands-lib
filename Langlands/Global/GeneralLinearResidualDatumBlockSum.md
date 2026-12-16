# The continued Weyl sum on singleton planes

For a datum Gram contour `C` with coroot chart `hc`, `C.blockSum hc f g`
sums the products of the Laplace weights, the scalar coefficients `g i`,
and the translated Weyl height tests, evaluated at a common vector of
complex block exponents. Its integral uses the conjugation convention of
`HeightIntervalChart.groupedEntry`.

Assume each `g i` is a block continuation of the corresponding compact
Levi average. `exists_blockSum_initial` takes a common upper bound for the
finitely many regularity thresholds. On every plane beyond it, the
coefficient identities and `initialPlaneKernel_weighted` recover the
original kernels. Given their integrability, `groupedPlanePairing_eq_sum`
then identifies the grouped integral with the sum of initial plane entries.

At zero real centre, all points on the singleton plane are purely imaginary.
The meromorphic domain contains these points, so testing holomorphy by the
identity functional gives continuity on the plane. The imaginary bound
gives polynomial growth with exponent zero. For a smooth compactly supported
profile, `integrable_weightedPlaneKernel` now applies to each term.
`blockSum_zero_mem` deduces membership of the grouped integral in the
interval Gram span whenever the condition on a single interval holds if
there is only one block.

`HasHigherDatumContourExpansion.of_blockSum` chooses the coefficients by
`exists_blockContinuation`. With at least three blocks the zero-centre
membership is automatic. Thus it suffices to show that the difference of
the two grouped integrals belongs to the same span for some arbitrarily
regular initial plane. Adding the imaginary-plane contribution and using
the initial identity proves the hypothesis of `of_initialPlanes`. The
difference remains a hypothesis of this reduction.
