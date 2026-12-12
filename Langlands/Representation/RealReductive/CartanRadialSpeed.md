# The speed bound for the Cartan radius

For \(\varepsilon>0\), `smoothedCartanRadius` is the smooth function
\(\sqrt{\varepsilon^2+B(X,X)}\), where \(X\) is the `cartanPFactor`.
The radial derivative formula gives its derivative along \(g\exp(tY)\)
as \(B(X,\operatorname{pr}_{\mathfrak p}Y)/\sqrt{\varepsilon^2+B(X,X)}\).
In a compact direction the numerator vanishes.

Let \(Y_i\) be `horizontalBasis`, orthonormal for \(B\) in the
\(B\)-orthogonal complement of \(\mathfrak k\). Set
\(c_i=B(X,\operatorname{pr}_{\mathfrak p}Y_i)\) and \(H=\sum_i c_iY_i\).
Both \(B(H,H)\) and \(B(X,\operatorname{pr}_{\mathfrak p}H)\) equal
\(\sum_i c_i^2\). The orthogonal projection comparison of
`CasimirHorizontalForm` bounds \(B(\operatorname{pr}_{\mathfrak p}H,
\operatorname{pr}_{\mathfrak p}H)\) by \(B(H,H)\).
Cauchy–Schwarz for \(B\) restricted to \(\mathfrak p\) then bounds
\((\sum_i c_i^2)^2\) by \(B(X,X)\sum_i c_i^2\). Dividing when the sum is
positive gives \(\sum_i c_i^2\le B(X,X)\), which also holds for a zero sum.
Consequently the squared derivatives of `smoothedCartanRadius` along the
horizontal basis sum to at most one.
