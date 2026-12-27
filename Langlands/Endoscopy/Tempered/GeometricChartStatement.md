# Transporters inside a convergent exponential chart

`Langlands.Endoscopy.Tempered.GeometricChartStatement` concerns an affine
group locally of finite type over a nonarchimedean local field \(F\) of
characteristic zero. Put \(\Omega=F^{\mathrm{sep}}\) and write \(j\) for
extension of rational group points to \(\Omega\).

For rational \(X,g\), the extended pair belongs to `DiagramExpPair`
if and only if `IsLieExponential G X g` holds. The latter asks for
convergence to the specified matrices in every finite dimensional matrix
representation.

Let \(e\) be an open partial homeomorphism from the rational Lie algebra
to the rational group whose graph on its source satisfies this rational
condition. It is a `ConjugacyChart`. More generally for \(X,Y\) in the
source and \(a\in G(\Omega)\),

\[
 \operatorname{Ad}(a)X=Y
 \quad\Longleftrightarrow\quad
 a\,j(e(X))\,a^{-1}=j(e(Y)).
\]

Consequently the stable Lie class defined using \(\Omega\) cuts out
exactly the geometric conjugacy class on the chart. This is a derived
comparison for passing from group tests to Lie orbital integrals in
AGIKMS, Appendix D.4, pp. 188–189. It requires convergence at the points
under consideration and gives no claim about the size of that domain.
