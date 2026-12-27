# Rational double classes and relevance

`DescentRepresentativesStatement` gives the orbit argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.1(1), pp. 871–872, applied before fixing the tuple of local classes,
as in VII.8.1, pp. 916–917. It also supplies the restriction of one system
of representatives to every tuple and to the relevant locus.

The groups in `DescentPlaces` are the geometric points in a global
`DescentInclusion` and its localizations from `DescentSelection`. A point
$y$ is in the global descent set when all $y\sigma(y)^{-1}$ are in the
image of the inclusion. `outside V` requires that at every place away from
$V$ its local double class meet the specified set `K v`. `profile V` records
the tuple of double classes at $V$, with the geometric subgroup acting on
the left and the local fixed group acting on the right. A fibre over a
profile is the part of `outside V` with that profile, whether relevant or not.

For a group action and a base point $\eta$, the element represented by $y$
is $y^{-1}\cdot\eta$. The intended action is twisted conjugation. The image
of the descent subgroup is required to lie in the stabilizer with finite
index. The finite conjugacy hypothesis gives finitely many elements whose
orbits under the fixed group cover the represented elements. It is the
input MW obtain using VI.2.1 and the local compact conditions. The statement
deduces finiteness of the double classes and existence of a finite set of
representatives. Global double equivalence preserves both the profile and
the conjugacy class under the fixed group.

Local relevance for a datum is supplied as a set of local double classes
at each place. `GoodAway` expresses the input of VII.5.5(4), p. 822, on the
specified unramified representatives. On `outside V` the local tests at
$V$ then suffice for relevance everywhere. Restricting any global system
of representatives by these tests gives a bijection onto the relevant
double classes. The geometric identifications, the compact conditions,
the finite conjugacy input, and relevance at unramified representatives
remain hypotheses.
