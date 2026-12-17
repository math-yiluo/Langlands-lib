# Point count for a rational finite-order twist

For a separated scheme \(Y\) of finite type over a separably closed
field of positive characteristic different from the prime \(\ell\),
`compactTrace ℓ f` denotes
\[
  \sum_{i\in\mathbb Z}(-1)^i
    \operatorname{Tr}\bigl(f^*\mid H^i_c(Y,\overline{\mathbf Q}_\ell)\bigr)
\]
for a proper endomorphism \(f\). The sum uses `finsum`. Its finiteness is
part of the boundedness assertion in `GeometricCompactStatement`.

Take \(X\) separated of finite type over a finite field \(k\) of order
\(q\) with \(\ell\) invertible in \(k\). Let \(e\) be a \(k\)-automorphism
whose positive power is the identity. `CompactModelCountStatement` says
that for \(Y=X_{\bar k}\) and \(f\) the base change of \(e\) followed
by the \(q\)-power Frobenius, the displayed trace is the number of
geometric points with \(e(x)=\sigma x\). Here \(\sigma\) is geometric
Frobenius, so the equation is equivalent to \(f(x)=x\). In particular,
the equation \(p\cdot\sigma x=x\) for a rational translation uses
\(e=T_{p^{-1}}\).

This is a comparison for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 8.1.6. Its source is `weilPointCount` for the
Weil unit at exponent one in `WeilConjectures.TraceFormula.Statement`
at `a25955cde4f85f67bef3149a6efc3efe20c22132`. The comparison calls for
identifying the resulting global operator with proper pullback under
geometric base change. The grading is as in `trace_eq_pointScalar_sum`
in `WeilConjectures.TraceFormula.PointTrace`, with the shift \(n=-i\)
giving the same parity as \(i\).
