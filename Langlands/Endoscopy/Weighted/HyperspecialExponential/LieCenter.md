# Central tangent vectors and geometric semisimplicity

`IntegralExponential.semisimple_of_central` proves a structural lemma for the
integral Lie lattice test of `HyperspecialExponential`. Over an algebraically
closed field in which two is nonzero, any central Lie element of a connected
reductive group acts geometrically semisimply in every algebraic matrix
representation. This applies to the geometric special fibre of a reductive
model in odd residue characteristic.

Choose a maximal torus, which splits over this field. The algebraic weights
decompose the Lie algebra as an internal direct sum. For each summand, the
projection intertwines the differential action of the torus with the scalar
given by the differentiated character, by the weight equation from
`Lie.TorusAdjointWeights`. A central vector is annihilated by that action.
On a nonzero weight with nontrivial summand, `rootDatumExistence` supplies
a coroot whose pairing with the weight is two. Evaluation on its tangent
therefore kills the corresponding component of the central vector.

Only the zero weight remains. The maximal torus centralizer theorem and
`Lie.zeroWeightMap_surjective_of_selfCentralizing` identify this space with
the image of the torus Lie algebra. The result follows from
`Lie.isSemisimpleElement_of_isSplitTorus` and functoriality. Distinct roots
can have equal differentials without affecting this argument.
