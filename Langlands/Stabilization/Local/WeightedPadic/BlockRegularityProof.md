# Unitary regularity and comparison of twisted chamber operators

`blockRegularity` proves `BlockRegularityStatement` for the full fixed
spaces of the twisted standard families.

First construct a regular block separately at each admissible compact-open
level. `standardIntertwining` gives the rational standard operators.
`chamberWallReduction` combines these operators with `standardComposition`
and `standardReturn` to obtain the adjacent wall identities on a common
neighborhood. For pole removal, `chamberClearing` decomposes the fixed
space using the simultaneous return eigenspaces. On each part it supplies
common scalar factors for both directions of the standard operators,
including the shift identity for the reciprocal factors.
`clearingReduction` uses this decomposition for the full and half shifts
and sums the continued weights. `blockAssembly` combines the wall
identities with these Laurent presentations to give a weight block with
denominator nonzero throughout the real torus.

Finally `blockComparison` gives invariance of the two operator families
under ambient twists. For two arbitrary levels it uses a third block at
the intersection of the compact-open subgroups. Both fixed spaces map
into this common space, where sections with equal inclusions coincide.
Compatibility for nested levels then identifies the two continued weights
on these sections at every parameter, including those outside the common
regular set.
