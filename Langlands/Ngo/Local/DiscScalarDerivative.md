# Logarithmic integrality of coefficient derivatives

`Langlands.Ngo.Local.DiscScalarDerivativeStatement` concerns fields \(K/k\)
and a fraction field \(F\) of \(O=K[[X]]\), with compatible \(k\)-algebra
structures. This includes \(F=K((X))\). Let \(d\) be a \(k\)-algebra section
of the projection from the dual numbers of \(K\) onto \(K\). Write
\(d(a)=a+\varepsilon\partial a\).

The assertion gives sections on \(O\) and \(F\) compatible with the inclusion
\(i:O\to F\). On \(O\) the infinitesimal part differentiates coefficients
by \(\partial\), so the parameter stays fixed. On \(F\) it satisfies
\[
  \partial_F(a)/a \in i(O) \qquad(a\in F^\times).
\]
The Lean equality clears the denominator. There is no assertion about
arbitrary derivations of \(F\) or extensions of \(F\).

This is an auxiliary result for the local fixed flag dimension problem
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47.
It supplies the scalar condition of `DiscBorelDerivativeStatement` for
coefficient derivatives on a Laurent series field. Its mathematical origin
is the decomposition of a nonzero series into a power of \(X\) and a unit.
