# The toral lower bound

These lemmas reduce the lower bound for all stabilizer dimensions in
`LieRegularStatement` to the existence of a generic conjugate of a toral
vector.

For a field extension, the split torus has dimension at least its character
rank. Indeed, the Lie dimension is unchanged under scalar extension, and
smoothness identifies it with the stalk dimension at the identity, bounded
by the dimension of the torus. The torus fixes any toral vector after
every further scalar extension to a test algebra. The description of the
adjoint stabilizer on affine points therefore puts the torus inside the
stabilizer. To compare dimensions, `dim_le_of_closed_subgroup` evaluates
this containment on the universal affine point. The resulting factorization
is inducing because the torus inclusion is a closed immersion.

Conjugation preserves the fibre dimension by `stabilizerDimension_act`.
If evaluation at such a conjugate is injective then the corresponding
prime of the function algebra is zero. Every point is a specialization
of this prime, so the fibre dimension inequality extends to every point
by `fiberDimension_mono`.
