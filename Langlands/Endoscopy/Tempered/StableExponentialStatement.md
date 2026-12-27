# Stable classes and rational exponential pairs

Let \(G\) be an affine group locally of finite type over a nonarchimedean
local field \(F\) of characteristic zero. Set \(\Omega=F^{\mathrm{sep}}\).
For a rational group point \(g\), `ChartRows.groupClass G g` consists of
the rational points conjugate to \(g\) over \(\Omega\). Write \(S_X\) for
the analogous set `LieKernel.stable` of rational Lie algebra points
geometrically conjugate to \(X\).

`Langlands.Endoscopy.Tempered.StableExponentialStatement` starts with
one pair \(X,g\) satisfying `IsLieExponential`. There exists a bijection
\(b:S_X\to\mathrm{groupClass}(g)\) pairing each \(Y\) with a rational
exponential of \(Y\). For \(Y,Z\in S_X\) and \(r\in G(F)\),
\[
  \operatorname{Ad}(r)Y=Z \quad\Longleftrightarrow\quad
  r b(Y)r^{-1}=b(Z).
\]

Let \(e\) be an open partial homeomorphism between the rational Lie algebra
and group satisfying `IsLieExponential` on its source. Every rational
orbit in \(S_X\) meets the source if and only if every rational orbit in
`groupClass G g` meets the target.

This is a derived comparison for the character expansion in AGIKMS,
Appendix D.4, pp. 188–189. A comparison of stable orbital sums needs
all rational classes within the geometric orbit, even when the exponential
chart is defined on a smaller neighborhood.
