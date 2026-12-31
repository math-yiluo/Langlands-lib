# Differentiating on the real orbital quotient

`KOrbitalDerivativesStatement` concerns the invariant orbital quotient
\(I(C)\) of a real \(K\)-space, with a finite-dimensional real chart
model on each component. It gives two assertions.

* If \(b_s\) are continuous complex linear functionals on \(I(C)\) and
  \(b_s(f)\to u(f)\) as real \(s\to0\) through nonzero values for each
  \(f\), then a unique continuous complex linear functional represents \(u\).
* Let \(a_x\) be continuous complex linear functionals parametrized by a real
  normed space \(E\), with \(x\mapsto a_x(f)\) smooth on \(E\) for every \(f\).
  For every \(x\), order \(n\) and tuple of directions \(d\), the rule
  \[
    f\longmapsto D^n(y\mapsto a_y(f))(x)[d]
  \]
  defines a unique continuous complex linear functional. It belongs to
  `geomOver C O` under the following conditions. There are orbit
  representatives as in `OrbitRepresentatives` on the components over
  \(O\), and \(\overline U\) is a neighborhood of \(x\). For every raw
  test supported away from `locus O`, evaluation of \(a_y\) on its
  projection vanishes for \(y\) sufficiently close to \(x\) in \(U\).
  The neighborhood may depend on the test.

The analytic input is the uniform boundedness principle on the complete
fixed support stages of `ArchTest.source`. Iterated differentiation uses
successive pointwise limits along real lines. In particular, no topology
on a space of parameter-dependent distributions enters the smoothness
assumption.

This is an auxiliary criterion for the use of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.11,
pp. 489–490. Equations (2) and (4) there evaluate local representatives
on geometric distributions over a semisimple class. The criterion
explains when a scalar derivative of a smooth family on the quotient
can be used as such a distribution. It does not assert that raw regular
orbital integrals extend smoothly across a singularity, or that all
geometric distributions arise this way.
