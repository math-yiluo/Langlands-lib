# Reconstructing Jacquet integrals from determinant moments

`SmoothModel.jacquetMomentShift` proves `JacquetMomentShift`. Write \(C_a\)
for the translated cone of threshold \(a\), and let \(C_t\) be the common
domain in the moment hypothesis.

Given \(r\), `shift_cone` applies `eventually_add_determinantShift` to the
zero exponent with threshold \(t-r\). This supplies one shift
\(\delta=4j\rho\) with \(C_r+\delta\subseteq C_t\).

Choose a basis \(e_i\) of the degree \(j\) determinant coefficient space.
By `exists_coeff_partition` there are coefficients \(f_i\) in the same
space such that \(\sum_i e_i(k)f_i(k)=1\) on the maximal compact subgroup.
For a section \(F\) at zero, form the compact profiles \(H_i\) by applying
`momentLift` with \(f_i\), then transporting back to zero. The lemmas
`sum_momentMul_momentLift` and `momentLift_flatTransport` give the identity
\[
 F_x(g)=\sum_i e_i(g)\,(H_i)_{x+\delta}(g).
\]
Here a subscript denotes flat transport. Evaluating at \(g=n^{-1}k\) with
\(k=\texttt{c.long}\), applying the linear form and multiplying by the
inverse character gives `partition_integrand`.

Take the sum of the assumed scalar continuations for \(e_i,H_i\), evaluated
at \(x+\delta\). Translating any affine line by \(\delta\) gives another
affine line, hence this finite sum is holomorphic along lines on \(C_r\).
There are finitely many agreement thresholds and finitely many positive
roots. For each root the trace dual is unique. Thus `common_cone` gives a
single cone on which all the shifted moments are absolutely convergent and
agree with their continuations. Interchanging the finite sum and integral
there and using `partition_integrand` gives the required agreement.
