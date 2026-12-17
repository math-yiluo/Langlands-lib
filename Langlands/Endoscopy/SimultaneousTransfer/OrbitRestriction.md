# Restriction to a proper orbit and integration

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
uses two support conditions. On the source the test has compact support.
On an auxiliary extension its support is compact modulo a central torus.
The two statements here isolate the analytic step common to these formulas.
They assume properness and do not assert it for a particular algebraic orbit.

Use the [subgroup and quotient measures](Centralizer.md) for a closed
subgroup $H$ of a locally compact, Hausdorff, second countable group $A$.
Use the Borel measurable space of the quotient topology on $H\backslash A$.
The ambient measure is a parameter in the compatibility condition.

* `OrbitIntegrableStatement` takes a proper map $\pi:H\backslash A\to X$
  to a Hausdorff space. A complex function on the quotient whose pullback
  to $A$ is continuous and whose nonzero set maps into a compact set $K$
  is integrable. Indeed, continuity descends by the quotient topology, and
  the support is contained in the closed compact set $\pi^{-1}(K)$.
  The compatible quotient measure is regular. This version allows a
  function evaluated upstairs on a central extension when the map $\pi$
  records the points downstairs.
* `WeightedIntegrableStatement` uses a point $p$ in a twisted space and
  $H$ contained in its stabilizer. `cosetOrbit` sends $Hx$ to $x^{-1}px$.
  If this map is proper and $\omega$ is a continuous complex character,
  the weighted restriction of every Schwartz–Bruhat test is integrable.
  When $\omega$ kills $H$, the pullback is
  $x\mapsto\omega(x)f(x^{-1}px)$, continuous by continuity of the orbit
  map and of the character and test. One can take $K$ to be the closed
  support of $f$. The other case gives the zero function by definition.

`weightedRestriction` implements linearity pointwise on representatives.
`integrateForms` turns a linear family of integrable restrictions into a
complex linear form using additivity of the Bochner integral on integrable
functions and its scalar multiplication identity. `measureFrame` uses
complex coordinates for the [Haar line](../SimultaneousTransfer.md),
with the chosen measure as unit. Neither integrability statement is proved
in this module.
