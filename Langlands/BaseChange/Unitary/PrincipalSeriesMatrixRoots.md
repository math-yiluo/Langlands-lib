# Root data from matrix entries

The construction gives the existence clause in `ForMatrixRootData` for the
full group and each standard Levi, assuming that two is a unit, that the base
residue cardinality exceeds one and that `EntryDegrees` holds.

`entryRootSet` is the image of the positive entries with neither endpoint fixed by the
involution. Enumerate this set and choose a representative of each weight. Simple roots are selected
by indecomposability in this finite set. The compact permutation matrices of
`PrincipalSeriesPermutationRepresentatives` give the required reflections,
whose action and coroot pairings are calculated in `PrincipalSeriesEntryReflections`.
For the action of an arbitrary Weyl element, pull back the two endpoints by
its permutation. The block condition is unchanged and the involution still
fixes neither endpoint. Reordering the endpoints supplies the sign.

The counts in `PrincipalSeriesEntryDegrees` give the required multiplicities.
Entries through a fixed midpoint have half the weight of an enumerated root.
Conversely the doubling criterion rules out an entry of twice an enumerated
weight. This describes the relative positive rays in the matrix formulation
of Casselman's spherical formula in `SimilitudePrincipalSeries`.
