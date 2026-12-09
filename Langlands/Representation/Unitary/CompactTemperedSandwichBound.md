# Spherical bounds for compactly smoothed tempered operators

Let \(\mu\) be an s-finite, left invariant and inversion invariant measure, finite on compact sets, on a Hausdorff topological group with its Borel measurable structure and measurable group operations. Let \(\pi\) be a unitary Hilbert action whose orbit maps are almost everywhere strongly measurable. Suppose the diagonal coefficients on a dense complex subspace belong to \(L^p(\mu)\) for every \(p>2\).

Let \(K\) be a compact subgroup equipped with a probability measure. Take a positive finite continuous inversion invariant weight \(w\) satisfying `HasSphericalProductFormula` for this probability measure. Assume that multiplication on either side by elements of any fixed compact set increases \(w\) by at most a common finite factor. For any continuous compactly supported complex functions \(f\) and \(g\), `compactTemperedSandwichBound` gives a finite constant \(B\) such that
\[
\|\pi(f)\pi(a)\pi(g)\|\le B w(a)\qquad(a\in G),
\]
where \(\pi(f)\) and \(\pi(g)\) are the integrated operators for \(\mu\).

Constant multiples of indicators of \(K\operatorname{tsupp}(f)K\) and \(K\operatorname{tsupp}(g)K\) give bounded compactly supported majorants \(F,Q\). The bi-invariant convolution \(F_a=F*Q(a^{-1}\cdot)\) majorizes the convolution of \(f\) with \(g(a^{-1}\cdot)\). For \(W=(F_a\circ\mathrm{inv})*F_a\), the square \(W*W\) has compact support and is bounded. The positive minimum of \(w\) on a compact set containing that support gives the comparison required by `temperedConvolutionOperatorBound`. The weighted integral of \(F_a\) is \(\int F(x)Q(y)w(xay)\,d\mu(x)\,d\mu(y)\) by the nonnegative convolution identity and left invariance. The compact multiplication bounds control this integral by \(Bw(a)\). Integration of convolution and left translation identifies the resulting operator with \(\pi(f)\pi(a)\pi(g)\).
