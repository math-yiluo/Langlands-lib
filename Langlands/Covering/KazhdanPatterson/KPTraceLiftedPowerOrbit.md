# Scalar integration on a lifted regular power orbit

This internal analogue of the linear scalar averaging argument handles a
central extension of $G=\mathrm{GL}_r(F)$ over a proper normed field. For
$x\in G$ and an element $\delta$ of the cover, `liftedPowerOrbit` conjugates
$\delta$ by a section value at the chosen representative of a coset in
$G_x\backslash G$, as in `coverOrbitalIntegral`.

Suppose projection is a local homeomorphism of topological groups, $G$ is
locally compact and second countable, $x^n$ is regular semisimple, $\delta$
projects to $x^n$, and the coefficients are killed by $n$. Then the lifted
orbit is continuous. Indeed the canonical power lift descends continuously
from the power map on the cover, since projection is an open surjection.
The difference between $\delta$ and that lift is a fixed central factor.
Conjugation equivariance of the power lift thus expresses the lifted orbit
as a continuous function of the ordinary orbit of $x$.

For $r,n>0$, `coverOrbitalIntegral_swap_scalar` applies to a compactly
supported test $u$, scalar lifts $s(a)$ over $a^n I$, a weight $\omega$,
and Borel measures finite on compact sets. Assume
$(a,y)\mapsto u(s(a)y)\omega(a)$ is jointly continuous. If $U(y)$ equals
the scalar integral of this function whenever $y$ projects to an $n$th
power, the orbital integral of $U$ equals the weighted scalar integral
of the orbital integrals of $u(s(a)\,\cdot)$. In fact, nonvanishing forces
the $n$th power of the ordinary scalar orbit into the compact projection
of the support of $u$. Properness from `proper_scalar_orbit_pow` gives
jointly compact support, so Fubini's theorem applies.
