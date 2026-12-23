# Central averaging with prescribed compact types

`CompactTransfer.CentralTestsStatement` concerns the auxiliary test
spaces used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, IV.2.1 and IV.3.4, pp. 441–443 and 462.
It gives a way to pass between ordinary tests and tests transforming
under a central character without increasing either compact type bound.

Let \(G\) be a linear real reductive group, \(X\) a topological twisted
space for \(G\), and \(C\) a closed central subgroup with Haar measure
\(\mu\). Fix a continuous character \(\chi:C\to\mathbb C^\times\).
In the auxiliary application \(\chi\) is the restriction of the
representation character to \(C\), and the tests transform by its
inverse. The result also allows nonunitary characters.

`centralSpace` consists of functions \(F\) on \(X\) smooth in the
chart \(g\mapsto g\delta\), with \(\chi(c)F(cx)=F(x)\), such that
the nonzero set in this chart lies in \(CS\) for some compact \(S\).
`Tests.central` uses this space and the same maximal compact \(K\)
and translation actions as `Tests.smooth`.

The assertion gives a linear map from smooth compactly supported
tests to `centralSpace` by
\[
  P f(x)=\int_C\chi(c)f(cx)\,d\mu(c).
\]
For either translation action, membership in the sum of isotypic
spaces indexed by any set of compact types passes from \(f\) to
\(P f\). For each \(F\) there is a single lift \(f\) with \(P f=F\)
for which this membership is equivalent for \(f\) and \(F\), on
each side and for every set of types.

This is a derived test function assertion. The construction uses a
smooth cutoff invariant on both sides under \(K\), normalized by
its central integral over the support of \(F\). The statement
concerns tests before taking stable orbital integral quotients.
