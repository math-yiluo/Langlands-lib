# Proof of bounds and localization for orbital rows

Pull a compact source set back to the source Lie algebra. Apply
`AdmitsCutoffs` there and carry the clopen target set into the target
coordinates. `OrbitalRows.J_congr` and `OrbitalRows.J_zero` give the
equalities for cutting off tests by that set.

For an open period subgroup of the target coordinates, pull the
subgroup back along the additive homeomorphism. Pullback of tests
restricts to a linear map between the two invariant test spaces.
By `ImageReduction.row` and the assumed Howe finiteness, the
restrictions of the individual orbital distributions on the bounded
family span a finite dimensional space. Each restricted coordinate
row lies in the image of this space under the dual map, since the
row is a finite weighted sum of those distributions.

For localization, take a compact set meeting all the selected target
orbits and enlarge it to a compact neighbourhood. A parameter detected
on the source belongs to the selected family. Choose a regular
representative in its target row and translate it into the smaller
compact set. A parameter neighbourhood contains the preimage under
\(r\) of a neighbourhood of its value. Continuity of the invariant at
the translated point gives a neighbourhood there missing every orbit
of the rows outside the prescribed parameter neighbourhood.

Intersect this neighbourhood with the compact bound and apply
`weylPatches`. Its test has nonzero integrated row value. Every row
outside the parameter neighbourhood vanishes on the test by
`OrbitalRows.J_zero`. The inverse of pullback carries the test back
to the specified coordinates, preserving the row values and placing
its support inside the image of the enlarged compact set.
