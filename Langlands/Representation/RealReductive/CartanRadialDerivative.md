# The radial derivative in Cartan coordinates

The inverse of `cartanDecomposition` supplies the smooth factor
`cartanPFactor g = X` in \(g = k\exp X\), where \(X\in\mathfrak p\).
`CasimirForm.cartanRadiusSq g` is \(B(X,X)\). The positivity of \(B\) on
\(\mathfrak p\) makes this square nonnegative, and uniqueness of the Cartan
coordinates identifies `cartanTube B r` with its sublevel set at \(r^2\).

For \(g(t)=g\exp(tY)\), write \(a(t)\) for its ambient unit and \(X(t)\)
for its Cartan factor. The identity \(a(t)^\dagger a(t)=\exp(2X(t))\)
follows from the unitary condition on \(k\) and self-adjointness of \(X(t)\).
Differentiating it at zero and multiplying by \(\exp(-2X(0))\) on the left
gives
\[
 Y+\operatorname{Ad}(\exp(-2X(0)))Y^\dagger
   = \operatorname{dexp}_{2X(0)}^{\mathrm{left}}\bigl(2X'(0)\bigr).
\]
Pair both sides with \(X(0)\) under \(B\). The adjoint action of
\(\exp(-2X(0))\) fixes \(X(0)\), and `form_expLeftDerivative` identifies
the pairing on the right with \(2B(X(0),X'(0))\).
Since \(Y+Y^\dagger\) is twice the projection onto \(\mathfrak p\) along
\(\mathfrak k\), the derivative of the squared Cartan radius is
\(2B(X(0),\operatorname{pr}_{\mathfrak p}Y)\).
