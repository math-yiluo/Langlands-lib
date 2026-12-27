# Positions over an orbit

The two counts used in Arthur, *A stable trace formula I. General
expansions*, §10, Lemma 10.2, pp. 133–134 and the rearrangement on
pp. 139–140, involve a choice of orbit followed by a choice within
the fibre. For instance, one first moves a Levi and then moves the
datum by its relative Weyl group. This module gives an elementary
group action construction for the corresponding position indices.

`PositionOrbit A P` describes a marked orbit with positions `place g`
in `P`. Left translation preserves and reflects equality of positions.
The surjection `send` carries elements stabilizing the marked position
to elements fixing the point of `A`. Consequently equal positions have
equal projections, by translating back to the marked position.
`ofAction` verifies the translation condition for an indexed action.

`Fibre` parametrizes the positions over the marked point by translates
of a second marked point `B.point`. `ofQuotient` works with a surjection
from the preimage of the first stabilizer to the second group. The
inverse image of the second stabilizer must be the stabilizer of the
position. Applying this condition to a quotient of two elements proves
the equality criterion for arbitrary lifts. `ofSubgroup` instead uses
a homomorphism into the preimage acting transitively on the fibre and
the analogous stabilizer criterion. Injectivity of this homomorphism
is unnecessary.

`Fibre.index` chooses a lift of the first orbit coordinate and translates
the member of the marked fibre given by the second. Equality determines
the first coordinate by projection, then the second by cancellation.
For `range_index`, translating any given position back by the chosen lift
of its projection gives a member of the marked fibre. Its representative
gives the missing second coordinate. `equiv` packages this as a bijection
onto the orbit. `Family.index` combines disjoint orbits and its range
is exactly their union. All actions, stabilizer conditions and disjointness
are inputs. Neither the choice of geometric representatives nor coverage
of positions outside this union is asserted here.
