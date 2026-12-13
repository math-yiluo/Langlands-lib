# A determinant multiplier on split rays

`shift_exists` implements the parameter shift used for the growth bound of Wallach, *Real Reductive Groups I* (1988), §5.5.2, pp. 152–153. It uses the nilradical determinant and finite translation space of `NilradicalCoefficientSpace` and the positivity estimate of `MinimalPrincipalSeriesShiftProof`.

Write \(D(x)\) for the determinant of the matrix with entries \(B(\operatorname{Ad}(x)n_i,n_j^\dagger)\) in a real nilradical basis. Its entries are real, and the Gram determinant at the identity is nonzero. Choose \(j\ge0\) so that \(\nu+\mu\) is in the open parameter cone for \(\mu=4j\rho\). The positivity estimate is applied to \(\nu+\rho\) to account for the subtraction in that estimate. Put \(f=D^{2j}\) and \(h=f|_K\).

For \(s=\exp H\) in the split component, the involution fixes both \(s\) and its inverse in the ambient algebra. In particular
\[
 \operatorname{Ad}(s)(b^\dagger)=(\operatorname{Ad}(s^{-1})b)^\dagger.
\]
Moving the split action to the second index of the matrix therefore multiplies its determinant by the determinant of \(\operatorname{Ad}(s^{-1})\) on the nilradical. The same factor occurs for right multiplication by \(s^{-1}\), giving \(D(s^{-1}x)=D(xs^{-1})\). Left invariance of the even power under the compact Levi and right covariance now give
\[
 f((sm)^{-1}k)=e^{-\mu(H)} f(k) \qquad(m\in M,\ k\in K).
\]

The translates of \(f\) span a finite-dimensional space. Following `InductionShiftOperator`, `mul_mem` bounds the span of compact translates of a product by the image of the two finite-dimensional orbit spans under bilinear multiplication. Admissibility gives smoothness. This works between arbitrary parameters for the same finite-dimensional inducing representation.

Write \(I_\nu\) for normalized induction. The translation formula of `InductionMultiplication` gives \(I_\nu(sm)(hy)=e^{-\mu(H)}hI_{\nu+\mu}(sm)y\). Since \(h\) is real, the compact \(L^2\) integral moves it to the first argument with no change. Thus
\[
 \langle a,I_\nu(sm)(hy)\rangle
 =e^{-\mu(H)}\langle ha,I_{\nu+\mu}(sm)y\rangle.
\]
Multiplication on the two sides uses opposite directions between the compact realizations.
