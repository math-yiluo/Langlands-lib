# Cutting a twisted orbit at its height

`sourceHeight` proves `SourceHeightStatement`. This is the orbital
calculation behind the description of $I_{ac}$ as a quotient in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.4, printed pp. 943–944 (PDF pp. 383–384), for the height of VIII.1.1,
printed p. 935 (PDF p. 375); source
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The underlying fact is that the height is constant on twisted conjugacy
classes, so a cutoff by a function of height multiplies each orbital
integral by a constant.

## Twist invariance and constancy on orbits

`rationalHeightChart_twist` proves the first conclusion. The linear part of
`rationalHeightChart` is `leviHeight` with values in its image
`heightLattice`; two values are compared on each invariant character $\chi$,
for which $\tau^*\chi=\chi$. By `localHeight_restrict`,
$H(\tau(m))(\chi)=H(m)(\tau^*\chi)=H(m)(\chi)$.

For an arbitrary `HeightChart` $C$ whose linear part $H$ is invariant under
$\tau$, `height_twisted_conj` expands the height of the twisted conjugate
$g^{-1}m\tau(g)$ additively as $o-H(g)+H(m)+H(\tau(g))$. Since
$H(\tau(g))=H(g)$, the two terms from $g$ cancel, so
$C.\mathrm{height}(g^{-1}m\tau(g))=C.\mathrm{height}(m)$.

## The cutoff on the orbit

`weightedOrbit_cut` shows that the weighted restriction of $(b\circ h)f$ to
the orbit of a regular point $i$ is $b(h(i))$ times that of $f$. When the
character $\omega$ is trivial on the neutral centralizer, evaluate at a
representative $g$ of a coset: the integrand is
$\omega(g)\,b(h(g^{-1}i\tau(g)))\,f(g^{-1}i\tau(g))$ and the multiplier is
the constant $b(h(i))$ by `height_twisted_conj`. Otherwise both weighted
restrictions are zero by the convention of `weightedOrbit`.

## Assembling the chart

Convergence on compact tests is `Source.convergence` applied to
`semisimpleOrbitProper` and `weightedIntegrable`. `sourceOrbitalChart`
uses the frame `measureFrame`, the index heights $C.\mathrm{height}(i)$ and
the forms `Source.normalized`; its support law follows from
`weightedOrbit_cut` by pulling the constant $b(h(i))$ out of the integral,
the factor `sqrtDiscriminant` being unchanged. With these choices the three
equalities `O.compact = S.tests h`, `O.value = S.normalized h` and the
formula for `O.ht` hold by definition.

For the last conclusion, let $f$ be almost compact and $y=h(i)$. The
compact slice $1_{h=y}f$ used by `OrbitalChart.almost` at $i$ has, by
`weightedOrbit_cut` with $b=1_{\{y\}}$, the same weighted restriction to the
orbit of $i$ as $f$ itself. Integrability of the restriction of $f$ thus
follows from that of the compact test $1_{h=y}f$, and the value of
`almost.orbital` at $i$ equals the normalized orbital integral of $f$
without the cutoff.
