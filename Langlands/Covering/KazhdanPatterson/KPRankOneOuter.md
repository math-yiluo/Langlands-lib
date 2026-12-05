# The outer integral of the rank-one composite

Let \(g_1,g_2\) be lifts of a simple reflection \(s=(i,i+1)\), with
\(Q=X^{g_2}\). Suppose the composite of the canonical scalar maps of
\(g_2\) at \(z\) and of \(g_1\) at \(z\circ s^{-1}\) is multiplication by a
constant \(a\) on the scalar functions of \(X_z\). This module expresses
\(a\) by one integral over \(F\), when \(z\circ s^{-1}\) lies in the
convergence chamber of \(Q\). It is part of the rank-one case of
Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem I.2.6 (printed pp. 67–68, PDF pp. 34–35).

- `kpTransvectionPowerLift_simple_symm_zero`: \(\tilde u^-(0)=1\).
- `KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector_one`:
  the unramified section of a test vector has value \(S_f(1)\) at \(1\).

`kpRankOne_eq_integral_outer`. Assumptions:

- the pairing \(H\) is skew, with radical \(F^{\times n}\) in the first
  variable;
- \(f\) is a vector with \(S_f(1)\ne0\), and \(f_N\) are its test vectors
  for \(N\ge N_0\);
- \(R\) is a nonempty set of representatives of \(F^\times/F^{\times n}\),
  and the levels satisfy \(N_d+\operatorname{ord}d=M\) and \(N_0\le M\);
- \(z\circ s^{-1}\) lies in the chamber of \(Q\);
- the composite is \(a\) times the identity.

Then the outer integrand \(\Phi\) (`kpRankOneOuterIntegrand`, module
`Langlands.Covering.KazhdanPatterson.KPRankOneTateIntegrals`) is
integrable. Its data are the root power character \(\chi\) of \(X\),
\(E=L(\chi_z)^{-1}\), \(T=\chi_z(\varpi)\) and \(M\). Moreover
\[
a=\varepsilon(g_1g_2)^{-1}\;L(\chi_{Q,z\circ s^{-1}})^{-1}\int_F\Phi .
\]

Proof. Evaluate the composite on the unramified section of \(f_N\) at
\(1\). In the chamber of \(Q\), the canonical map of \(g_1\) is
\(L(\chi_{Q,z\circ s^{-1}})^{-1}\) times the convergent integral over the
root group (`kpCanonicalScalarFamily_simpleSwap_eq_integral`). This gives
\(a\,S_f(1)\) as that factor times an integral over \(t\). Substitute
\(t\mapsto dt\) and sum over \(d\in R\). By the continuation of the
averaged inner value (`sum_kpCanonicalScalarFamily_dilate_eq_innerValue`,
module `Langlands.Covering.KazhdanPatterson.KPRankOneContinuation`), the
summed integrand is \(\varepsilon(g_1g_2)^{-1}|R|S_f(1)\,\Phi(t)\) for
\(t\ne0\). Points are null. Divide by \(|R|\,S_f(1)\ne0\).
