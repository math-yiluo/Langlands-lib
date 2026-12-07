# Complex rank-one moments

The compact matrix of the complex rank-one chart, described by
`ComplexUnitary.chartCompact_val` (module `ComplexUnitaryCompactChart`), has entries
linear in \(1,z,\bar z\), divided by \(\sqrt{1+|z|^2}\). The scalar monomials
for integration in this chart are \(z^p\bar z^q(1+|z|^2)^d\).

As background: for a pair of characters of \(\mathbb C^\times\), the full rank-one
Gamma factor of G. I. Olshanskii, *Intertwining operators and complementary series in
the class of representations induced from parabolic subgroups of GL(n) over a locally
compact division algebra*, §5.2, printed p. 253, depends on the absolute angular weight
of the quotient character. The module does not use that factor. Its regularizer
`chartRegularizer ε u = 1/Γ(u+ε/2)` depends only on the parity \(\epsilon\) of the
chart degree, and it arises from the radial moment calculation below as a common
denominator for all monomials of that parity.

The integrability estimate applies \(|z|\le\sqrt{1+|z|^2}\). Polar
coordinates separate the radial integrand from \(\exp(i(p-q)\theta)\).
Integration in the angle gives zero for \(p\ne q\). For \(p=q=j\) and
\(\operatorname{Re}(d)+j<-1\), the formula is
\[
  \Gamma(-d)\int_{\mathbb C}|z|^{2j}(1+|z|^2)^d\,dz
  =\pi\Gamma(j+1)\Gamma(-d-j-1).
\]
The base case is `ComplexPartialSqCpow.integral_add_sq_cpow`. The
recurrence writes \(|z|^2=(1+|z|^2)-1\), subtracts the moments at two
consecutive exponents, and applies the Gamma shift identity.

For \(d=-u-1-m/2\), the integrability bound holds when
\(\operatorname{Re}(u)>0\) and \(p+q\le m\). Write \(m=2l+\epsilon\)
with \(\epsilon\in\{0,1\}\). A surviving diagonal term has \(j\le l\).
In its regularized integral the ratio
\(\Gamma(u+m/2-j)/\Gamma(u+\epsilon/2)\) is a rising factorial of
degree \(l-j\). Its remaining dependence on \(u\) is the entire
reciprocal Gamma function at \(u+1+m/2\). Thus
`exists_differentiable_chartIntegral` constructs an entire continuation
of the regularized integral for any finite sum of chart monomials whose
denominator degrees have a common parity \(\epsilon\). The multiply-in
factor is \(1/\Gamma(u+\epsilon/2)\).
