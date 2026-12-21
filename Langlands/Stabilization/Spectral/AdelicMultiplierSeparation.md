# Separating the two labels by operators on adelic tests

The lemma on multipliers in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. II, X.5.4, pp. 1212–1213, first separates
the infinitesimal character and then the spherical character outside \(V\).
`AdelicMultiplierSeparationStatement` formulates the vanishing argument
with explicit hypotheses on integrated operators.

Use the family \((\pi_i)\), coefficients \(a\) and norms of
`AdelicSemiFinite`. Write \(T_i(f)\) for the **ordinary** integrated
operator using the full adelic left Haar measure. The twisted trace uses
the operator of the rational origin on the right. Let \(E\) be a set of
adelic tests. Each \(f\in E\) is required to lie in some finite global
test types and some finite archimedean test types. These may depend on \(f\).

* `AdmitsMultiplier` for \(m\) requires that each \(f\in E\) admit
  \(g\in E\) with \(T_i(g)=m(\nu_i)T_i(f)\) simultaneously for every \(i\).
* `AdmitsPeaks` asks for such an \(m\) for each \(R>0\) and Hermitian
  \(\nu_0\) with \(\|\operatorname{Re}\nu_0\|\le R\), with
  \(m(\nu_0)=1\) and \(|m(\nu)|<1\) for all other Hermitian \(\nu\) in
  this region. This is the bound on multiplier values needed in the
  iteration argument on p. 1212.
* `AdmitsOutsideHecke` at \(V\) means that for any \(f\in E\) and any
  outside Hecke algebra element \(b\) there is \(g\in E\) with
  \(T_i(g)=c^V(b)T_i(f)\) whenever \(\pi_i\) has label \(c^V\).
  The outside algebra gives its compact open level volume one.

Suppose \(E\) admits the separating multipliers and
\(\operatorname{tr}\pi(f)=0\) throughout \(E\). The first conclusion is
\(\texttt{traceAt}(a,\nu,f)=0\) for every \(f\in E\) and every \(\nu\).
For \(V\supseteq V_{\rm ram}\), if all components are unramified outside
\(V\) and the outside Hecke action is available on \(E\), the second
conclusion is
\(\operatorname{tr}\pi_\nu(c^V)(f)=0\) for every \(f\in E,\nu,c^V\).

For the second application in X.5.4 the tests include insertions of
unramified factors at additional finite places. The formulation leaves
open the realization of the multiplier and Hecke actions on those
particular tests and passage to the local invariant quotients.
