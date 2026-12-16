# The line-bundle twist by scalar dilation

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 56, uses the multiplicative group action to twist the Lie algebra,
the toral bundle and the characteristic scheme by a line bundle. Section 4.2.3
on pp. 57–58 uses the resulting characteristic morphism. `lineTwistFunctor`
gives the functor of this associated bundle over a scheme `Y`. One can take
`Y` to be the curve and `C` to be the characteristic scheme of a quasi-split
form already over the curve. The action `Dilation C` on every test scheme
is by units of the ring of global functions, naturally in the test scheme.

For a line bundle `D`, `LineFrame D Z` is an isomorphism from the pullback of
`D` to the structure module on `Z`. For two such trivializations `e` and `t`,
`e.ratio t` is the unit acting by `t ∘ e⁻¹` on the structure module. Ratios
multiply along changes of trivialization and pull back as functions. This uses
`evaluateFrame` for composition of pullbacks and `structureAutScalar` for the
identification of automorphisms with units. `localFrame` gives trivializations
on open neighborhoods covering `Y`.

A `TwistedPoint` over `Z` assigns coordinates in `C` to each trivialization after
each change of test scheme over `Z`. The coordinates pull back naturally. A
change from `e` to `t` applies the dilation by `e.ratio t`. In weight one this
is exactly the change from `e(v)` to `t(v)` for a vector in the line. For a
fixed trivialization on `Z`, `TwistedPoint.frameEquiv` proves that this
coordinate alone determines the point and takes every possible value. Its
inverse restricts the chosen trivialization and uses the ratio to convert
to the requested one. The cocycle law for ratios and the action law ensure
compatibility.

`LineTwist δ D` consists of an actual scheme over `Y` and an isomorphism
from its lifted functor of points to this presheaf. `coefficient T D` selects
the scheme in a family of such representations. The construction of the
presheaf and the coordinate equivalences does not require a representation.
Existence of a representing scheme is a separate representability assertion.
When a representation is given, `LineTwist.chart` provides the corresponding
equivalence on maps, with pullback and transition formulas. For a scalar-
equivariant morphism, `Dilation.Equivariant.map` is obtained by composing the
coordinates of the universal point and applying the target representation.
`map_chart` proves the expected formula in each trivialization.
