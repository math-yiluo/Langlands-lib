# Real polynomial sublevel volumes

James Arthur, *The local behaviour of weighted orbital integrals*, Lemma 7.1
(pp. 258–259), bounds volumes on which polynomial norms are small. Here is a
real version adapted to varying polynomials in the logarithmic integrals of
Lemma 6.1 (p. 253). The normalization uses evaluation at a point. When a
family varies continuously and the limiting polynomial is nonzero, one
can fix a point where the limiting value is nonzero and retain a positive
lower bound there in a neighborhood of the parameter.

Let \(E\) be a finite dimensional real normed space with additive Haar measure
\(\mu\), and \(F\) any real normed space. `PolynomialOnLines d p` requires
continuity of \(p:E\to F\) and that on every affine line \(x+ty\) every
continuous real linear functional applied to \(p\) is a polynomial in \(t\)
of degree at most \(d\). Ordinary vector polynomials of total degree at most
\(d\) have this property by substitution.

For compact sets \(K,S\subset E\) and fixed \(d\), there exists \(C\ge 0\)
such that for every such map, \(x\in S\) and positive integer \(N\),
\[
 \mu\{ z\in K : (d+1)(2N)^d \|p(z)\| < \|p(x)\|\} \le C/N.
\]
The bound uses the same \(C\) for all these maps and evaluation points.
If \(p(x)=0\) the strict sublevel is empty. The statement uses the real
value of the measure, which is finite on subsets of \(K\).
