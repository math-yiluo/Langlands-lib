# The unitary identity as a rational descent pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.4, pp. 818–819, describe local pairs by an endpoint and a
choice of transporter satisfying (1) and (2). VII.8.4, p. 920, uses the
rational version and then changes base point to count a fibre. Here the
rational base point is the identity in the original twisted chart.

For the geometric point $q=C.q(x)$ and a positive parameter $p$,
`Chart.rationalPairs` imposes both the endpoint condition and equality
of the positive readout for the chosen transporter. The latter includes
the connected discrepancy in `PrenormParameters.Readout`. Thus it keeps
the representative of the parameter, even before quotienting by the
Weyl action. `UnitaryDescentStatement` assumes this readout at the
identity, as supplied in the diagonal calculation of `UnitaryAction`.
It applies to any frame and transporter with the given readout.

Write $\psi$ for the geometric group isomorphism in the chart. The
statement gives the element $(1,x)$ of $D_F$ and a bijection from
$Y_1$ onto $D_F$ with formula
\[
 y\longmapsto (y^{-1}\theta(y),x\psi(y)).
\]
The first component is given by its geometric point and the second
component is in the quasi-split chart. This is right conjugation in the
original group. The condition that the first component is rationally
conjugate to the identity is exactly equality with the double class of
$1$ for `Chart.inclusion`, the inclusion induced by `stableι`.

## The local tuple

`Chart.places` uses `PlaceDescent` for the same inclusion at every
completion and for the restriction maps. The level sets $U_v$ are in
original geometric coordinates. A local transporter $y_v$ passes the
level test if $y_v^{-1}\theta(y_v)\in U_v$. The hypothesis for
`UnitaryProfileStatement` is that $1\in U_v$ except at finitely many
places. For example it holds for subgroups containing the identity at
all finite places. No condition is imposed at a place once it is in $V$.

The global base element gives a class in the cohomology kernel, and at
each completion the localized transporter and class are the local base
element and its invariant. For all sufficiently large finite $V$, the
fibre over **this** tuple contains the global base element. Every finite
system of representatives in the sense of `DescentPlaces.Represents`
has exactly one element returning to the rational identity class in
that fibre. The assertion does not require all local tuples to lift or
all rational classes in this particular local fibre to coincide.

For a specified family $B_v$ of relevant local classes,
`DescentPlaces.GoodAway` expresses the outside condition of VII.5.5,
p. 820 and following. Under that hypothesis global relevance of the
base element is equivalent to testing its tuple at the places of $V$.
This last assertion leaves those individual tests open.
