# Stabilizer slices of plane congruence subgroups

`IsFrameAdjoint.planeLevelSlice` pulls an ambient set back to the finite
adelic line group via its identification with the plane stabilizer.
For an integral plane parameter and the weighted block lattice of
`HermitianPlaneLattice`, `IsWeightedGramChart.planeLevelSlice_eq` identifies
the slice of the plane congruence subgroup with `frameLineLevel`.

In fact, the block formula of `HermitianWeightedPlane` reads the weighted
displacement from the designated test columns. Membership in the block
lattice therefore implies the weighted line condition by injectivity of
`gramRows`. Conversely, a matrix in that lattice has entries in the
scaled order. On the test window the dual column is integral, since the
level parameter and its adjoint are integral. Multiplication by the
matrix followed by insertion lands in the scaled grid. The displacement
formula thus gives the full window condition. The line equation identifies
the weighted displacement of the inverse with the adjoint of the original
weighted displacement. Stability of the order gives the inverse test.

For the inverse evaluation projection, inversion in the subgroup realizes
every orbit point. Right cancellation in the subgroup shows that the fibers
in stabilizer coordinates are the same slice. This proves the rectangle
identity. If the subgroup is compact open, its intersection with the closed
stabilizer and its continuous image in the plane are compact. The resulting
finite weight is the product of the line-level Haar measure and the orbit
measure, for any plane measure finite on compact sets.
