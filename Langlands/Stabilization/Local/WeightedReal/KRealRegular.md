# Regular orbital distributions on a real K-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.3, pp. 474–475, use the inclusion of the orbital distributions
in the continuous geometric dual. V.1.11, pp. 489–490, starts from regular
orbital integrals on a real K-Levi and compares local representatives over
semisimple classes. `KRealRegularStatement` establishes the inclusion and
the measured evaluation formula for the strongly regular generators in the
K-space quotient of `GeometricTransfer.KOrbital`.

Take an index $p$ in component $i$. Write $Z_p$ for the full stabilizer
and $M_p$ for its algebraic identity component. With the chosen quotient
measures, `KOrbital.eval_proj` gives the functional on compact tests as

$$
 d_p(f)=|D(p)|^{1/2}[Z_p(\mathbb R):M_p(\mathbb R)]
 \int_{Z_p(\mathbb R)\backslash M_i(\mathbb R)}
 \omega_i(x) f_i(x^{-1} p x)\,d\dot x .
$$

The formula uses the twisted action. The integral is zero by convention
if $\omega_i$ is nontrivial on the full stabilizer. In the other cases the
index converts the full stabilizer quotient to the neutral one. Thus the
convention with the additional inverse component index uses
$[Z_p(\mathbb R):M_p(\mathbb R)]^{-1}d_p$ and gives the same span. The data
`C` contain the convergence of each component integral on smooth compact
tests. Continuity here is for the invariant quotient of the locally convex
inductive limit using uniform convergence of all word derivatives on
compact sets at fixed support.

The statement asserts that evaluation defines a unique continuous linear
functional on `KOrbital.I C`, supported on the rational orbit `kRegularOrbit`
and geometric over `geometricSemisimpleClass`, the semisimple points
geometrically conjugate to the given strongly regular point. With $v$ the
vector of chosen component measures, pairing $d_p\otimes m$ with a measured
test $f$ gives $m(v)$ times `kRegularValues C f` at the index. In particular,
the coordinate dual to $v$ recovers the regular value.

For every set of indices $R$, `kRegularSpan C R` lies in the sum of the
spaces `atGeometricClass` for these geometric classes. This
allows a subsequent restriction to indices regular in an ambient space.
The statement does not characterize all orbital distributions, impose the
ambient condition or assert a density theorem for regular points.
