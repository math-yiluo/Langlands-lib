# The original Weyl quotient and the enlarged list

This is the Levi side of the change of summation in Arthur, *A stable
trace formula I. General expansions*, §10, Lemma 10.2, pp. 133–134 and
the regrouping on pp. 139–140. The two coordinates are a Levi in the
Weyl orbit and a datum in the relative Weyl orbit. We use the original
places to form the quotient, even when the positions of the actual
summation are indexed at an enlarged set of places.

## Input and action

For a `LeviLists` system $Y$, the type `Y.Old` pairs a Levi with a proper
class at the original places or, only for a quasi-split Levi, the
residual term. `Original` requires a finite Weyl group acting both on
these pairs and on the Levis, with equivariant projection. Its `Classes`
are the actual orbits of pairs. They are finite because `old` embeds the
pairs into the finite enlarged position list. The action on pairs extends
by the identity on the complement of that embedding. The result is `move`.
Consequently two translates in the enlarged list can agree only when
their original pairs have the same class, by `separate`.

For each class, `Relative` requires the Weyl data for the quasi-split
form and a surjection from the original Levi stabilizer to the relative
group there. Its stabilizer test asks that the inverse image of the
relative datum stabilizer fix exactly the marked pair. Using that
relative group for the inner form gives `inner`. Projection and the
stabilizer test give `transport` from `UnipotentWeylPositions`.

## Coordinates

The two-orbit construction in `UnipotentPositionOrbits` now gives an
embedding for the whole family. By `translated` its values are embedded
original pairs. Conversely, every pair is a translate of the chosen
representative of its quotient class. This proves `range_positions` and
gives the equivalence `coordinates` with `Y.Old`. Classification recovers
the first coordinate, by `coordinates_class`. At each pair of orbit
coordinates the Levi index is the first orbit point, by `levi`. In
particular `base_levi` identifies the Levi of the base position with the
Levi of the chosen representative independently of the lifts used in
forming the coordinates.
