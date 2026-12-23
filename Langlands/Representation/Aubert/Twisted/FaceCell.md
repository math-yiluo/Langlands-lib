# Exterior sign on the open-cell Jacquet comparison

Fix a comparison of a Levi complex with an ambient complex, a compatible
action on the two diagrams, and a map of ambient smooth representations
intertwining the ambient automorphism. `FaceAction.innerTerminal` first
restricts this map to the Levi and then applies signed terminal transport
in degree \(k\). On the other side, take ambient terminal transport in
degree \(k+\#\kappa-\#\iota\) and then restrict it using the second
parabolic with the same Levi coordinates.

`FaceAction.cellMap_apply` compares these two maps through the signed
Jacquet comparison built from a unit. If the unit commutes with the
action at the given vector, applying the restricted ambient action after
the comparison gives the comparison after the inner action, multiplied
by the sign of the permutation of the exterior simple roots. Indeed,
`LeviCompatibility.restrict_square` passes the scalar from
`FaceAction.terminalMap_apply` through Jacquet restriction by taking a
representative in the coinvariant quotient. The unit equality then gives
the desired formula.

`FaceAction.oppositeCellMap_apply` uses the volume-normalized open-cell
unit. It assumes an ambient involution, trivial intersection of the
inducing parabolic with the second radical, cofinal compact open factored
levels, and the modulus identity for that unit. The unit equality follows
from `LeviCompatibility.cell_unit`. This is an internal calculation for
the component question in AGIKMS, Appendix B, §§B.2–B.5.
