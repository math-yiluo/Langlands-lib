# Continuation of the selected integral from grid kernels

`KPSelectedGridContinuationStatement` relates the pointwise expansion in
`KPSelectedIntertwiningFiniteGrid` to `HasKPSelectedSphericalContinuation`.
It assumes a finite grid of terms, each with a joint archimedean kernel and
one local kernel at each selected finite place. For every parameter in the
Eisenstein convergence set, the finite kernels must be integrable for the
transported local product measures. Multiplying their integrals by the products
of the reciprocal local factors gives entire functions. The analogous joint
archimedean integrals are assumed to be integrable in the convergence set with
all input inversion gaps above a common bound. Their normalized values must
extend holomorphically to the strip in `HasKPSelectedSphericalContinuation`
for each presentation of the infinite Hecke characters.

The denominator identity `kpSphericalComplementDenominator_prod_eq` groups
the reciprocal factors at all infinite places and transposes the remaining
finite products from inversion-first order to place-first order.
`kpSelectedGridContinuation` multiplies each continued archimedean term by
its finite entire factors and sums over the grid. It includes the inverse
selected-place covolume to the power given by the number of integration
inversions. On the common convergence chamber,
`kpSetIntegralSelectedIntertwining` supplies this covolume factor and changes
the restricted adelic integral to the product integral.
`kpSelectedGridIntegral` then integrates the grid terms, and the denominator
identity identifies their normalized sum with the normalized selected integral.

This implication combines the Library's product integration and complementary
denominator formulas. The resulting selected continuation is the analytic
input to the global factorization in `KPSelectedSphericalContinuation`.
