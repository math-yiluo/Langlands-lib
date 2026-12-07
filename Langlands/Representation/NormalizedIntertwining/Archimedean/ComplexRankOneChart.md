# Complex rank-one compact chart

The rank-one compact chart for the complex elementary swap uses matrices in
\(U(2)\) with entries in \(\{1,-1,z,\bar z\}\) divided by
\(\sqrt{1+|z|^2}\). The radial factor of the swap is
\((1+|z|^2)^{-u-1}\), with \(u\) the difference of the two inducing
exponents. This is the rank-one integral underlying the archimedean
character case of G. I. Olshanskii, *Intertwining operators and complementary
series in the class of representations induced from parabolic subgroups
of GL(n) over a locally compact division algebra*, §5, printed pp. 252–254.

The proof expands a polynomial in the compact entries and their conjugates.
A term of degree \(m\) contributes \(c z^p\bar z^q(1+|z|^2)^{-m/2}\)
with \(p+q\le m\). Multiplying the compact matrix by \(-I\) multiplies the
term by \((-1)^m\). If the function has sign \((-1)^\epsilon\) under this
multiplication on the chart, projection onto that sign leaves an expansion
using only degrees congruent to \(\epsilon\bmod 2\).
`ComplexRankOneMoments.exists_differentiable_chartIntegral` then gives
integrability for \(\operatorname{Re}(u)>0\) and an entire continuation of
the integral multiplied by \(1/\Gamma(u+\epsilon/2)\).

`exists_differentiable_compactChartIntegral` uses the polynomiality of
continuous \(U(2)\)-finite functions to apply this computation to a compact
vector.

On the standard module of characters with weights \(l_0,l_1\), covariance
under the diagonal matrix \(-I\) gives the sign \((-1)^{l_0+l_1}\).
`exists_differentiable_adjacentChartIntegral` applies this sign after
restricting to the two adjacent rows and right-translating by the compact
evaluation point. The equal shift of the two inducing exponents under
restriction preserves their difference and both weights.
`chartRegularizer_weightParity_ne_zero` proves that the factor is nonzero
if \(\operatorname{Re}(u)-(l_0+l_1)/2\) is outside the integers. Indeed, a
zero would give \(u+\epsilon/2=-n\) for \(n\ge 0\), and
\((l_0+l_1-\epsilon)/2\) is an integer.
