# Rational symbol of the normalized radial recursion

`MatrixRadialRationalSymbolStatement` concerns the rank \(n\) normalized radial
recursion over a field \(k\) of characteristic zero. In the spectral field
\(F=k(Y_1,\ldots,Y_n)\), form the Cartan function field \(K=F(X_1,\ldots,X_n)\).
With \(D_i=X_i\partial_{X_i}\), let \(S_r\) be the sum of the entries after \(r\)
steps of `matrixRadialLaxStep` with diagonal operators \(P_i=D_i+Y_i\).
The theorem `matrixRadialRationalSymbol` shows \(S_r(1)\in F\).

The proof extends the polynomial Euler derivations by localization. Their
commutators vanish on polynomials by the coefficient formula for the Euler
derivations, so they vanish on the fraction field as well.
`matrixRadialLaxPowerSum_commute` gives \(QS_r(1)=S_r(Q1)\) for
\(Q=\sum_i(P_i^2-(n-1)P_i)\). Subtracting the scalar \(Q1\) from \(Q\)
gives the shifted Euler operator with shifts \(2Y_i-(n-1)\).
The coefficient of \(Y_j\) in its exponent expression at an integral vector
\(e\) is \(2e_j\). Hence its only integral zero is \(e=0\), and
`rationalEulerKernel` gives the asserted independence of \(X\).
