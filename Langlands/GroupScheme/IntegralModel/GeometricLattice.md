# A smooth model for a bounded group of unramified points

`GeometricReduction.exists_smooth_model` takes a smooth affine group
over a nonarchimedean local field and a subgroup of its points over
the maximal unramified extension. The subgroup must be stable under the
field automorphisms over the base and have bounded matrix entries in
a closed linear embedding over the base. The theorem gives a smooth
model over the base integers whose unramified integral points contain
the subgroup.

The construction adapts `maximalBoundedIntegralModel` to a subgroup
which need not be maximal. Use the lattice spanned by the translates of
the standard basis by the subgroup. Entry bounds give a full lattice by
`MatrixRepresentation.isStableLatticeFor_orbitLattice`. The embedding
is defined over the ground field, so the action on matrices applies the
field automorphism to each entry. This carries a generating column to
another generating column. Since the automorphism preserves the integers,
induction on the span shows that it preserves the lattice as well.

Use the general linear model associated to the lattice, take the
schematic closure of the group and smoothen. The resulting integral
points are exactly those elements for which both the matrix and its
inverse preserve the lattice. They include the given subgroup. To show
that the matrix of a conjugate preserves the lattice, first apply the
inverse field automorphism to a vector, then the original matrix and
finally the field automorphism. The same test applies to the inverse
matrix.

For the maximal unramified field, `fixedFieldIntrinsicIntegers_eq`
identifies the valuation ring with the actual fixed-field integers.
`separableUnramifiedArithmetic` supplies the discrete valuation,
Henselianity and algebraically closed residue field needed in the
construction. The stability just proved permits descent by
`unramifiedSmoothModelDescent`. The isomorphism over the identity of
the generic fibre preserves the integral-point subgroup.
