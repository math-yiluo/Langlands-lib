# Scalar Jacquet continuation by determinant shifts

`SmoothModel.JacquetMomentShift` is a reduction for the scalar continuation
hypothesis of `ScalarJacquetGluing`. Write \(C_t\) for the translated positive
cone with threshold \(t\), and \(F_x\) for flat transport of a section at zero
to exponent \(x\).

Assume there is one real \(t\) such that for every natural number \(j\),
every \(e\) in `P.nilradicalCoeffSpace j`, and every smooth section \(F\)
at zero, the moment
\[
 \int e(n^{-1}k)\,\omega(F_x(n^{-1}k))\,\chi(n)^{-1}\,d\mu(n),
 \qquad k=\texttt{c.long},
\]
has a scalar extension analytic along every complex affine line on \(C_t\).
Here \(n\) ranges over the cell domain and the character uses the inclusion
into its ambient subgroup. Absolute convergence and agreement are required
on a cone \(C_s\) that can depend on \(j,e,F\).

Then for every \(F\) and every real \(r\) the ordinary integral without the
factor \(e\) has a scalar extension analytic along lines on \(C_r\), agreeing
with the integral on some \(C_s\). The conclusion concerns scalar functions
only. It imposes no compatibility across profiles.

The reduction comes from `ArchimedeanWeylShift` and `ArchimedeanWeylMoment`.
The shift \(4j\rho\) moves all of \(C_r\) into \(C_t\) for large enough
\(j\). The compact partition `exists_coeff_partition` and the identity
`sum_momentMul_momentLift` express each section as a finite sum of
coefficient multiples of shifted sections with fixed compact profiles.
This implication uses the same section identities for the Jacquet
integrand and assumes no equivariance of the inducing form.
