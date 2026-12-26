# Local support of the invariant parameter coefficient

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.9 (1), p. 768, and VII.3.7 (1), (3), p. 794, give two tests
for the support of the invariant distribution attached to a global
parameter \(X\). The statement concerns the invariant side of these tests.

`RationalSupport` assumes VI.2.3 (6) on each nonzero rational summand
\(A(V,C,\omega)\). There must be a rational representative of \(C\) whose
local conjugacy class meets the prescribed twisted level at every place
outside \(V\). `RationalLocalization` includes the compatibility at \(V\)
used in VII.1.12. Its class clause identifies membership of the localized
rational orbit in a stable class with membership of the global parameter
in the corresponding fibre. `RationalPlaces` assumes the parallel pointwise
compatibility outside \(V\). A semisimple rational point has a local
semisimple representative in the specified diagonal coordinates, with
stable parameter given by restriction.

Under these hypotheses `ParameterSupportStatement` says that if
\(A(V,X,\omega)\ne 0\), the restriction of \(X\) comes from a stable
class at \(V\) and at each omitted finite place (`Realized`). At every
omitted place the class can be represented in the level itself
(`MeetsLevels`). Thus failure of local realization forces vanishing.
Under `Good`, the root tests outside \(V\), failure of `GoodLevel` also
forces vanishing. The latter predicate uses the intersection criterion
of VII.1.6 (i)–(ii) for the additional level tests. The ellipticity and
central character conditions of VII.3.7 and the endoscopic distribution
are outside this statement.
