# Scalar covariance of the corrected star lift in even degree

`KPStarSignScalarLaw` expresses the scalar sign formula of Kazhdan–Patterson,
*Towards a generalized Shimura correspondence* (1986), Theorem 2.1 (ii).
For a scalar \(a\) and a matrix \(g\), the sign changes by the quadratic Hilbert
symbol of \(a\) and \((-1)^{r(r-1)/2}\det(g)^{r-1}\).

`kpTwistedStarMap_scalar_mul_of_even` uses this formula as a hypothesis. The
power of a scalar lift is computed with the torus pairing, and the power of
its product with a lift of \(g\) is computed with the central commutator
formula. The two powers of the Hilbert pairing reduce to quadratic symbols
because the degree is even. Skewness makes the determinant correction
multiplicative. Its scalar factor cancels the determinant part of the torus
power, and the two quadratic signs cancel against the scalar sign law.

`kpHeckeIntegralIdentity_unit_of_scalar_mul_of_even` applies this covariance
to the unit orbital identity. The two central characters give the same
translation factor, and the centralizer quotient and Weyl factors are
preserved under scalar multiplication.
