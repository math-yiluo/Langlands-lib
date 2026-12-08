# Vandermonde-normalized orbital integrals on the regular unitary torus

`unitaryNormalizedOrbital` defines the function used on the regular locus of
`UnitaryOrbitalDerivativeLimitStatement`. It multiplies the conjugation integral
over the group by the Vandermonde and divides the integral by the common regular
centralizer mass \(c(2\pi)^{|\iota|n}\).

`unitaryNormalizedOrbital_eq` applies the Weil formula from
`UnitaryRegularOrbitalIntegral` after translating nonvanishing of the Vandermonde
into distinctness of the circle eigenvalues in each factor. The trace-density
normalization in `UnitaryTorusMass` makes the centralizer mass the stated positive
constant, so it cancels in the formula for the quotient orbital integral.

`contDiffOn_unitaryNormalizedOrbital` uses the smoothness of the group integral on
the open set of regular angles. Multiplication by the smooth Vandermonde and
division by a fixed scalar preserve smoothness there. The collision derivative
of the Vandermonde itself is nonzero by `collisionDerivative_vandermonde_ne_zero`
in `UnitaryCartan.Vandermonde`.
