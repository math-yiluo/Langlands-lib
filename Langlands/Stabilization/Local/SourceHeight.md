# Heights and normalized twisted orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.1, printed p. 935 (PDF p. 375), use the affine height on the
twisted space. VIII.1.4, printed pp. 943–944 (PDF pp. 383–384), recall
$I_{ac}$ as the quotient by vanishing orbital integrals. `SourceHeightStatement`
relates this description to `OrbitalChart.almost` on rational points.

Let $F$ be a nonarchimedean local field of characteristic zero. Use the
rational chart of `Endoscopy.SimultaneousTransfer.Source` on a connected
reductive $M$ with scheme twist $\tau$ of finite geometric outer order.
This includes the continuous character, Haar measure, centralizer models
and compatible quotient measures. The orbital indices are the points of
`Regular` for this twist.

`rationalHeightChart` uses the homomorphism `leviHeight` with target its
image `heightLattice` and an arbitrary origin $o$ in this image. Its local
constancy follows from openness of the common norm kernel. The statement
gives invariance of its linear part under $\tau$.

For any `HeightChart` $C$ on the same points with twist-invariant linear
part, the height is constant on twisted conjugacy classes. The statement
asserts convergence on compact tests and constructs an `OrbitalChart`
with the same compact tests as `Source.tests`, the normalized orbital
forms `Source.normalized`, and index height $C.\mathrm{height}(i)$.
For every almost compact test $f$ the integrand on the quotient by
the neutral centralizer is integrable. The value of `almost.orbital` is
$$
  |D(i)|^{1/2}\int_{M_i(F)\backslash M(F)}
  \omega(g) f(g^{-1}i\tau(g))\,d\dot g,
$$
with `sqrtDiscriminant` for the first factor, `Source.neutral` for the
measure and the `weightedOrbit` convention of zero when the character is
nontrivial on the neutral centralizer. Thus taking the joint kernel on the
compact components at their indexed heights gives the kernel of the
actual normalized orbital integrals of $f$.
