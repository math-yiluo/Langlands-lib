# Comparison of spherical actions through central convolution

Let $S$ be the spherical Hecke space of a compact open subgroup for a fixed
central character. For two representations with this central action,
`commonSphericalScalars` consists of the functions acting on both fixed
spaces by a common scalar. The operator is linear in the function, as tested
by matrix coefficients using finite support on the central coset quotient.
This gives the submodule structure. `commonSphericalScalars_mul` proves
closure under convolution by multiplying the two scalar actions.

Suppose both representations are admissible with a fixed line, over a
locally compact totally disconnected Hausdorff group with a Haar measure.
For a central cell function with nonzero value at its representative,
`mem_commonSphericalScalars_iff` identifies membership in this submodule with
equality of the compact corner characters at the ordinary double coset.
Indeed, `sphericalCosetOperator_eq_smul_corner` gives the same nonzero
factor on both lines. Evaluating at a nonzero vector recovers the scalar,
and cancelling the factor gives the criterion.

For use on the source of a transfer, `sphericalCell_eq_top_of_adjoin` gives
a criterion for any submodule of $S$ to equal $S$. It must contain the unit
and be stable under left convolution by nonzero central cells whose ordinary
double cosets generate the compact corner. Apply `sphericalCell_mem_of_adjoin`
to each supported cell of value one. Their span is the whole spherical
space by `mem_span_sphericalCosetFunctions`, using all group elements as
representatives.
