# Tangent bounds and scaling for adjoint stabilizers

The dimension of an affine group of finite type over a field is bounded by
the dimension of its Lie algebra. At the identity this follows from the
identification of the Lie dimension with the cotangent dimension and the
height theorem for the maximal ideal. Translation gives the same inequality
at rational points. An arbitrary point lifts to a rational point over its
residue field. Flatness of the projection bounds the coheight of the
original point by that of the lift, and extension of scalars preserves the
Lie dimension. Taking the supremum of coheights proves the bound. This
argument allows singular and disconnected groups.

For an element centralizer, its tangent subspace lies in the kernel of the
adjoint endomorphism. Indeed, in finite linear coordinates its elements
are killed by the differential of the adjoint representation evaluated at
the given vector. This differential acts by the Lie bracket. A closed
subgroup representing the centralizer maps injectively on tangent spaces
with this subspace as image.

At a field point of the Lie algebra the stabilizer fibre represents the
element centralizer after base change. The Lie equivalence for base change
transports the kernel bound to the coefficient field. This yields
`stabilizerDimension_le_ker_ad`.

Finally the adjoint action is linear over every test algebra, so stabilizing
a vector implies stabilizing every multiple of it. Comparing dimensions
using the resulting inclusion, then applying the same argument with the
inverse scalar, gives `stabilizerDimension_smul` for nonzero scalars.
