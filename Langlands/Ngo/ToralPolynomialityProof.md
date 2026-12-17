# From freeness to homogeneous polynomial generators

`toralPolynomiality_of` derives `ToralPolynomialityStatement` from the free
basis assertion and `GradedRegularSubalgebraPolynomialStatement`. A finite
lattice basis identifies the toral algebra with the polynomial algebra in the
full rank of the lattice. It is therefore regular. Its free module basis over
the invariants gives both module finiteness and faithful flatness, so regularity
descends by `IsRegularRing.stacks_of_faithfullyFlat`.

Transport the invariant subalgebra into the polynomial coordinates. It is closed
under each homogeneous projection by `toralInvariants_component`. Regularity
and module finiteness transfer across the coordinate isomorphism and its
restriction. The graded subalgebra theorem now gives polynomial generators
of positive degrees in these coordinates. Pull them back, and apply
`toralCoordinates_change_homogeneous` to verify homogeneity of the same degrees
in every lattice basis.

`toralPolynomiality` applies the reduction to `toralCoverFree` and
`Langlands.CommutativeAlgebra.gradedRegularSubalgebraPolynomial`. The
number of generators is the rank of the entire character lattice. Thus
central directions are retained, and in rank zero the family is empty.
