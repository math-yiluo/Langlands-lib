# The adjoint roots of a split maximal torus

The differential of an algebraic character sends negation to negation.
The dual-number value of the character on a tangent point has constant
coefficient one. Multiplying it by the value of the inverse character
therefore gives a zero sum of their infinitesimal coefficients.

For a maximal torus of a connected reductive group in characteristic zero,
`adjointWeightSpace_zero_eq_torusRange` identifies the simultaneous zero
weight with the differential range. The comparison with algebraic weights
reduces this to surjectivity of `zeroWeightMap` for a self-centralizing
subgroup. `exists_root_of_adjointWeight` identifies each nonzero simultaneous
weight with nonzero weight space as the differential of an algebraic root.

If two root differentials are proportional, evaluation on cocharacter
tangents gives proportional integral lattice pairings. Choosing one
cocharacter with nonzero first pairing and cross-multiplying gives a
nontrivial integral relation between the algebraic characters. The
reducedness theorem for the algebraic roots makes the two characters equal
or opposite. Evaluation on the chosen cocharacter then gives scalar \(1\)
or \(-1\).

Over an algebraically closed field of characteristic zero,
`exists_adjointRootTriple` takes the normalized opposite root vectors from
the rank-one central-cover calculation. The Jacobi identity puts their
bracket in the zero weight space and hence in the torus Lie algebra. Its
bracket with the first vector is twice that vector, so the differentiated
root takes the value two on the bracket.
