# Height bounds for the differentiated Eisenstein summands

The theorem `kpEisensteinSections_envelopingDerivative` shows that
the Kazhdan–Patterson inducing space is stable under every
archimedean enveloping derivative. The derivatives preserve
smoothness and finite level. The left covariance relations for
the torus, the lifted unipotent groups, and the rational diagonal
torus are preserved because the derivative commutes with the
corresponding left translations.

In the strict convergence chamber, summing the derivative of the
inducing section over the same rational Borel cosets gives a function
whose norm is bounded by \(C_X H(p(e))^d\), where \(p\) is the cover
projection, \(H\) is the adelic matrix height, and \(X\) is the
enveloping operator. The theorem
`kpEisensteinSeries_hasDerivativeSeriesGrowth` chooses a single
exponent \(d\) for all \(X\).

Indeed, the spherical bound for each differentiated section uses the
same exponent vector \(\lambda+\rho\). The right-translation bound for
this weight factors out \(H(p(e))^d\) from every summand, leaving a
constant times the summable weight on rational coset representatives.
Taking the sum of this bound gives the asserted estimate.
