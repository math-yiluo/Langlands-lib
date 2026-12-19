# Tangent matrices over the base ring and its field fibres

This module compares the brackets and tangent matrices used in the integral
Lie lattice criterion. The comparisons follow from the Library's functoriality
of differentials, base change for smooth Lie modules and the calculation of
the bracket as a matrix commutator.

For an affine group over a ring with a monomorphic matrix representation,
`fibre_bracket` checks the bracket after the field-fibre comparison by applying
the injective tangent matrix. On either side one obtains the commutator of
the same two matrices.

For a reductive group, `fibre_zero` concerns an algebraically closed field fibre
where two is nonzero. Suppose all brackets of a model tangent with other model
tangents vanish after changing coefficients, and its tangent matrix becomes
nilpotent. Smooth scalar extension expresses every tangent over the field as a
sum of scalar multiples of model tangents. Hence the given vector becomes
central. The central tangent result from `LieCenter` makes its matrix semisimple,
so nilpotence forces the matrix to vanish.

For a reductive integral model over the valuation ring of a local field,
`exists_faithful` uses integral matrix coefficients to obtain a closed linear
embedding. `modelTangent` writes the model's Lie map in the ordinary Lie algebra
of the generic group. The bracket comparison follows by `fibre_bracket` and
functoriality under the generic isomorphism. For `modelTangent_matrix` the
isomorphism in the Lie map cancels its inverse in the generic representation,
leaving the naturality of tangent matrices under coefficient extension.
