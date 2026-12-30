# Support of ordinary chamber coefficients

This module applies the archimedean support condition of Mœglin–Waldspurger,
vol. 1, I.5.2, pp. 120–123, to the ordinary Cartan quotient of
`ChamberCayleyOrbital`. Write $L={}^0G$. The orbit and the relation in this
module use conjugation by $L$, the group of integration.

For a measured Cartan base $a$ with lift `T.x`, a chamber `c` and a regular
direction `v` in it, `Source.orbitalRay` gives the one-sided expansion of
the discriminant-normalized integral at $a\exp(tv)$. Each coefficient
`read n` is a continuous linear functional on the quotient. For small
positive $t$ the chosen index has the indicated exponential translate as
its base. Continuity of the lifted exponential proves convergence to $a$.
Vanishing of the test on an orbit gives zero integrand by evaluation
on quotient representatives. Thus `OnRelation.over` from `ArchOrbitLimits`
applies, giving support over

$$
  \{b:(a,b)\in\overline{\{(y,g^{-1}yg):y,g\in L\}}\}.
$$

At any base, including singular ones, `supported_invariant` gives support
in the fiber at $a$ of each Hausdorff-valued continuous invariant.

For a regular base, `limits_eq_orbit` identifies the displayed set with
the single orbit of $a$. Indeed, let $C$ be the open set of regular
conjugates of the given Cartan. The Weyl discriminant is continuous and
conjugation invariant, so any limit $b$ as above is regular. For a pair
approaching $(a,b)$ the first entry eventually lies in $C$, hence so does
its conjugate. As $C$ is closed inside the regular locus, $b$ lies in $C$.

Over $C$ the Cartan conjugation map is proper by
`isProperMap_cartanConjOrbit_regular`. Its product with itself maps the
closed set of pairs with equal Cartan coordinate onto the relation on
$C\times C$. In fact if $x^{-1}ux$ is the first point then conjugating it
by $g$ gives the same Cartan coordinate $u$ with representative $xg$.
Conversely representatives $x,y$ with equal coordinate give conjugator
$x^{-1}y$. Properness makes this image closed, proving the assertion.

It follows that `geometric_regular` puts all coefficient functionals at
such a base in `geomAt` for its orbit. This supplies both the support
condition and finite orbit support. The singular case above gives a
support bound and does not assert finiteness of the orbits in that bound.
