# Convolution by the complex compact Dirac family

For each normalized complex principal series there is a compact-finite
standard vector \(\xi\), a scalar function \(b(t)\), and a constant \(A>0\).
Let \(\kappa_t\) be the compact profile of \(b(t)\) times the right
translate of \(\xi\) by `scaleElement n t`. For \(t\geq 1\), the scalar
and the translating matrix height are bounded by \(A t^N\) for one
nonnegative integer \(N\). On forward-phase profiles of degree at most
\(d\), left convolution against \(\kappa_t\) differs from the identity
by at most \(A(1+d)^2/t\) times the supremum norm.

At an evaluation point \(z\), the convolution tests the kernel against
\(k\mapsto f(k^{-1}z)\). Inversion on \(U(n)\) exchanges entries with
transposed conjugate entries and therefore preserves degree. Right
translation preserves degree as well. Diagonal Haar averaging gives an
inverse-phase test whose pairing against the kernel equals the original
convolution. At the identity the averaged test equals \(f(z)\), by
forward covariance of \(f\).

The averaged test has supremum norm at most \(\|f\|\). The Lipschitz bound
in `UnitaryPolynomialLipschitz` gives a bound in the spectral matrix norm.
The continuous linear map from row-sum-norm matrices to operators on
Euclidean space bounds that norm by a rank-dependent multiple of the
row-sum norm. The quantitative test estimate in
`ComplexStandardCompactDirac` now gives the claimed relative error.
