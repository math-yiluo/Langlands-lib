# Parabolic descent in an auxiliary extension

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35 and I.3.1 pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
use orbital integration on the quotient group with test functions on the
central extension. They extend Levi restriction to this setting on p. 57.
The normalized integral follows Waldspurger, *La formule des traces locale
tordue*, §5.4 p. 125 (`waldspurger-2012-formule-traces-locale-tordue`, PDF
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`),
as explained in [ParabolicIntegral](ParabolicIntegral.md).

## Coordinates

Use [auxiliary extensions](Auxiliary.md) $J\to H$ and $N\to M$ with
identified central tori. `AuxiliaryLevi` specifies [Levi coordinates](LeviCoordinates.md)
for $M\subset H$ and $N\subset J$, commuting with the projections and the
central inclusions. Write $j_1$ and $j$ for the inclusions on twisted
spaces and $\pi$ for the projections. Projection identifies the two
unipotent radicals on rational points, with inverse $u\mapsto u_1$.
`SameCharacter` requires the characters to agree on the identified center.
`Measures` requires Iwasawa normalization downstairs and the same measure
on the corresponding neutral centralizers under Levi inclusion for each
common regular point upstairs.

`AuxiliaryTorusStatement` asks that the neutral centralizer of the
projection of a strongly regular lift be a torus. Over the geometric
field the central extension has torus kernel, and the neutral centralizer
should be the image of the neutral centralizer of the lift. The full
centralizer downstairs need not be commutative. `toral` applies this
statement twice and uses commutation with $j$ to verify the domain for
both determinant calculations.

## The integral

For $y$ in the upstairs twisted Levi define `constant` by

$$
 \delta_{\widetilde P}(\pi y)^{1/2}
 \int_{U(F)\times K} f_1\big(k^{-1}j_1(y)u_1 k\big)\,du\,dk.
$$

The conjugation by $k$ is through an arbitrary lift, via the action in
[Stable](Stable.md). No measure on the upstairs compact group enters.
`AuxiliaryTestStatement` asks that this give a linear map into the Levi
tests of inverse central character and support compact modulo the center.
The support condition is on the projected chart, so the compactness
argument uses the parabolic closed embedding downstairs.

`AuxiliaryOrbitStatement` asks for equality at each common regular point
of the normalized individual Levi orbital integral of this test and the
ambient orbital integral of $f_1$. It assumes convergence on both sides,
the character and measure conditions above, the projected torus statement
and the radical Jacobian and discriminant statements. The reason to expect
the same change of variables as downstairs is that the commutator on
the upstairs radical projects to the one downstairs and the radical lift
is unique. Passage from individual orbits to stable classes is separate.
