# Local orbital quotients and geometric support

`OrbitalGerm.OrbitalSupportStatement` compares the duals in `OrbitalGerm`
with support on the space of points. The three assertions use an
`OrbitalSpace A p` and a totally disconnected locally compact Hausdorff
class space $Y$. Here $p$ assigns a class to each regular index.

## Point and test data

A locally compact sigma-compact nonarchimedean group $G$ acts continuously
on a totally disconnected locally compact Hausdorff space $X$. There is
a continuous invariant map $\pi:X\to Y$ with only finitely many orbits
in each fiber. A surjective complex linear map $T$ from the locally
constant compactly supported tests on $X$ presents the orbital quotient
$A.Q$. Pulling a test back by the action of $g$ multiplies its image by
$\omega(g)$ for the specified locally constant character. Evaluation at
$i$ kills the image of any test vanishing on $\pi^{-1}(p(i))$.

For ordinary orbital integrals the intended action is twisted conjugation
and the map records the semisimple class. For stable orbital integrals one
uses the stable class and the stable quotient. The hypotheses include the
presentation of that quotient and finiteness of the rational orbits in
its fibers. These geometric properties need to be checked for any given
application.

## Assertions

* `FiberSupportStatement` concerns a finite subset $S$ of $Y$. A form
  $\tau$ on $A.Q$ belongs to the sum of the local duals over $S$ exactly
  when $\tau\circ T$ annihilates every test vanishing on $\pi^{-1}(S)$.
* `FiberDimensionStatement` asserts finite dimensionality of the local
  test quotient at $c$ and bounds its dimension by the number of orbits
  in $\pi^{-1}(c)$.
* `FiniteOrbitSupportStatement` identifies the sum over all classes with
  `OnFiniteOrbits`, meaning that $\tau\circ T$ annihilates every test
  vanishing on some fixed finite union of orbits. The finite union may
  depend on $\tau$.

The comparison follows the cutoff argument in C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), I.5.1(1) pp. 119–120, I.5.4(1) pp. 129–130 and II.2.1 pp. 259–260
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
If a test vanishes on the relevant fibers, the image of its compact
support misses the classes and is closed, giving vanishing in the local
quotients. Conversely, for a test with zero regular evaluations near
the classes choose a clopen neighborhood of the finite set inside that
vanishing region. Cutting the test down to the inverse image of this
neighborhood preserves its values on the fibers and gives zero in $A.Q$.
The annihilator of a finite intersection is the sum of the annihilators.
Taking finite sums over classes now gives the support description because
$\pi$ is invariant with finitely many orbits in every fiber.

The dimension bound is a derived refinement. On one fiber the pullbacks
of the local dual are equivariant distributions. The separating tests
of `Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTests` therefore
span the local quotient after projection, by algebraic duality.
