# One geometric family for the co-tempered character stage

`LocalSystem.StageGeometry` arranges the realizations in
`LocalGeometricAubert` for the character part of AGIKMS §1.10 and
Theorem 5.4.1. Fix an index \(G\) and one family through its standard
degree for each coefficient field. In the field of \(G\) the realizations
are required for every co-tempered parameter of \(G\), and for parameters
of indices through that degree that are both tempered and co-tempered.
Each realization uses the restriction of the same family to its own
degree.

`construct_of_geometry` gives `ConstructedCharacters` on the extension
of the initial local system. Its inputs are the two cut reductions
`PrincipalReductionStatement` and `OrderedAubertStatement`, operator
data on the extension, `StageGeometry` there, `OverlapTests` on the
original row transfers in the field of \(G\), and Hypothesis 5.1.1 on
the initial row system. `construct_of_geometry_early` obtains the last
input from `Below` and `Early`. The result includes the prescribed
pairing, both character relations in row and point normalizations and
multiplicity freedom on the same packets.

The proof first extracts the virtual comparisons at each parameter
in the intersection. `comparison_of_geometry` applies the cut reductions
using the tempered input at the exchanged parameter. This step needs
no assignment of the resulting packet. `comparison_of_through` enlarges
the degree bound on the two factor keys without changing their sums.
The matching spans and determinant conditions on the original system
persist on the intersection because extending the table preserves
tempered entries and the matching relations. `overlap_of_geometry`
can therefore apply `overlap_of_tests`. Transporting this compatibility
back to the original family gives precisely the hypothesis used by
`construct_of_hypothesis511`.

This argument is conditional on the stated geometry, reductions and
test conditions. In particular, the existence of a spanning collection
of matches with principal preimages on both factors is an input.
