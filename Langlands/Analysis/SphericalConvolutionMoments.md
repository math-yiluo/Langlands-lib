# Hölder bounds for moments of convolution powers

`SphericalConvolutionMomentsStatement` assumes a continuous positive
symmetric function \(\phi\) with the spherical product identity for a
probability measure on a compact subgroup. It uses a left and right
invariant measure on the ambient group. For a nonnegative continuous
compactly supported function \(f\) that is bi-invariant under the
subgroup, put \(M=\int f\) and \(c=\int f\phi>0\). For any continuous
nonnegative \(u\in L^p\) with \(p>2\), there is a constant \(D\geq 0\)
such that
\[
  \int f^{*m}u \le D\bigl(M^{1-2/p}c^{2/p}\bigr)^m
  \qquad(m\ge 1).
\]
The convolution powers are indexed by \(m-1\).

For \(g=f^{*m}\), the proof applies Hölder to \(g^{1-2/p}\) and
\(g^{2/p}u\), then Cauchy–Schwarz to \(g\) and \(u^{p/2}\). The resulting
bound is \((\int g)^{1-2/p}(\int g^2)^{1/p}(\int u^p)^{1/p}\).
The mass formula \(\int g=M^m\) and square-integral bound
\(\int g^2\le Cc^{2m-1}\) give the claimed geometric growth. This uses
the moment and Hölder method of Cowling, Haagerup and Howe,
*Almost L² matrix coefficients* (1988), Theorem 1, printed p. 101,
in particular the estimates around (11) and (13).
