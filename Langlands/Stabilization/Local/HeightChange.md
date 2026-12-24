# Changing the height coordinates of an almost compact class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1, p. 935 and VIII.1.4, pp. 943–944, use height fibres
to define the almost compact space. The realization in VIII.4.4,
pp. 975–977, uses that space and its orbital quotient. The following
coordinate invariance is a consequence of these constructions.

Let $e:A_M\to A$ be an additive isomorphism from the group of height
coordinates of a Levi chart $M$. `LeviChart.reindex` applies $e$ to
the origin, the linear height and the height of each regular index.
It keeps the group, Haar frame and compact orbital forms. In particular,
the compact test quotient is unchanged. The corresponding change to
`Epsilon.Parameters` replaces the height of each parameter $y$ by
$e(H(y))$.

`HeightChange` identifies the almost compact tests by the identity on
functions. The induced linear equivalence on orbital classes preserves
regular evaluations and the images of compact tests. The component of
the new class at $e(a)$ is the old component at $a$.

`Epsilon.HeightChangeStatement` asserts the existence of such a change
assuming separation by orbital evaluations (`QuotientStatement`).
For any such change, transport both the exterior comparison map and
the realized defect by the equivalence on classes. Then every clause
of `Epsilon.Realizes` holds in the new coordinates, including uniqueness
and evaluation on geometric distributions. This allows the height image
in character coordinates to be replaced by an isomorphic lattice for
spectral calculations. The isomorphism is an input.
