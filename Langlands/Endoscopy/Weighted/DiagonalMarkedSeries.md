# Rational expansion at the marked places

Let \(A\) denote the deck invariant ring on either chart of a diagonal
pencil over \(k\). The expansion along the marked branch has coefficients
in \(k\) when restricted to \(A\). The resulting injective \(k\)-algebra map
\[
  \mathrm{markedSeries}: A \longrightarrow k[[X]]
\]
sends the invariant parameter to \(X\). Its extension of coefficients to
\(K\) is precisely the expansion of the corresponding function on the
cover (`map_markedSeries`).

Indeed, `frobenius_atOrder` of `DiagonalBranch` identifies arithmetic
Frobenius on every coefficient with translation of the function by the
deck multiplier. The latter fixes the function, so all coefficients are
fixed and lie in \(k\). Restrict the expansion to the image of the
injective map \(k[[X]]\to K[[X]]\) and invert that map on its image.

Injectivity and the value on the parameter follow by extending
coefficients again and using `DiagonalUniformizer`. Vanishing of the first
\(m\) coefficients can also be tested after that extension. Thus divisibility
by \(X^m\) detects membership in the \(m\)-th power of the marked base
place (`markedSeries_dvd_iff`). Finally the composite with projection from
the parameter line sends polynomials to their power series. Taking the
truncation of any given series provides an approximant modulo \(X^m\)
(`markedSeries_approx`).
