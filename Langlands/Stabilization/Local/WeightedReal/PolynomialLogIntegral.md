# Logarithmic weights of real polynomial families

Arthur, *The local behaviour of weighted orbital integrals*, Lemma 6.1
(p. 253), uses weak continuity of distributions given by products of
logarithms of polynomial norms. In the application on p. 254 the test
amplitude also varies. `PolynomialLogIntegralStatement` gives a real
parameterized form on a fixed measurable region contained in a compact set.

Let \(E\) be a finite dimensional real normed space with additive Haar
measure \(\mu\), and \(Y\) a topological space. For a finite index set
let \(p_i:Y\times E\to F_i\) be continuous with values in real normed
spaces. At each parameter \(y\), each \(p_i(y,\cdot)\) must be nonzero
somewhere, and each must satisfy `PolynomialOnLines` for a common degree
bound \(d\). For continuous \(a:Y\times E\to\mathbb C\) and a measurable
subset \(B\) of a compact set \(K\subset E\), the integral
\[
 \int_B a(y,x)\prod_i\log\|p_i(y,x)\|\,d\mu(x)
\]
converges absolutely at each parameter and depends continuously on \(y\).
`polynomialLogWeight` denotes the real product. It uses Lean's convention
\(\log 0=0\). The empty product is one.

Intersecting an open integration domain with a common compact support of
the amplitudes gives such a region. Real vector polynomials with continuously
varying coefficients and bounded total degree give examples of these
families. The statement concerns this integral in polynomial coordinates.
The reduction of the twisted orbital sums to those coordinates is separate.
