# Nearby and vanishing stalks at a point of zero special restriction

The specialization triangle has special restriction, nearby cycles, and
vanishing cycles as its three terms. This module compares the last two terms
at a point of the strict special fibre. The comparison is used in the
local–global computations of Laumon (1987), Proposition (2.5.3.1),
printed pp. 165–167.

`pointStalkAction_naturality` starts with a map commuting with the semilinear
maps on the strict special fibre. Naturality of the pullback-square comparison
transports the commutative square to the pullback at the point. Naturality of
the derived adjunction and its counit gives the square after direct image to
`Spec ℤ`. Applying the coefficient-section functor gives the square on the
stalk coefficient complexes.

`isIso_nearbyToVanishingStalk` pulls the specialization triangle back to a
rational point. The pullback is triangulated, so if the first term is zero,
the second arrow is invertible.
`nearbyToVanishingStalkIso` takes the isomorphism of stalks with that arrow
as its forward map.
