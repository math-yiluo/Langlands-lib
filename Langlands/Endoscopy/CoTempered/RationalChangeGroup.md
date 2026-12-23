# Rational realizations under a topological group isomorphism

This is an internal transport construction for using a connected matrix
realization in another model of its group of points, for instance the
special orthogonal subgroup inside the full orthogonal group. It uses an
isomorphism of topological groups throughout. It makes no assertion about
transport across a proper subgroup inclusion.

For `e : H ≃ₜ* G`, `RationalRealization.changeGroup` keeps the connected
scheme, torus and cocharacter and composes the chart on points with the
inverse isomorphism. Membership in the resulting rational parabolic system
is membership of the image subgroup in the original system.

`ClassicalLevi.changeGroup` uses inverse images of the Levi and radical.
Restriction of the isomorphism to the parabolic preserves complementarity,
and the normalizer inclusion pulls back along the homomorphism. Closedness
of the radical follows by continuity. The Levi coordinates are the original
product coordinates composed with the restricted isomorphism.

`ClassicalLevi.RationalData.changeGroup` keeps all the scheme morphisms,
the full split component and its scalar cocharacter, the orientation,
the standard face and the conjugating point. The new point membership
and scalar identities follow by cancelling the two coordinate changes.
`ClassicalParabolics.changeGroup` uses that a larger proper parabolic in
`G` would pull back to a larger proper parabolic in `H`. Thus
`ClassicalParabolics.RationalRealization.changeGroup` supplies the data
for every maximal proper member in the new model.
