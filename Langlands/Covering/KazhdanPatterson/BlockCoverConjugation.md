# Conjugation in the block model of a covered Levi

`blockCoverPowerSubgroup` is the subgroup of the product of the separate twisted block
covers whose block determinants are `e`-th powers. It is normal as the kernel of the
block determinant map to a product of power quotients. Over a nonarchimedean local
field with `e` nonzero in the field it has finite index.

`blockAssembly` sends a tuple of block-cover elements to the element of the extension
by the block cocycle with the same base tuple and the product of the coefficients.
For a tuple `x` of determinant-power blocks and an arbitrary tuple `w`,
`blockAssembly_mul_eq` shows that multiplying the assembly of `w` by that of `x`
equals multiplying the assembly of `w * x * w⁻¹` by that of `w`. The cross factors
of the block cocycle at either product are one by bimultiplicativity and the
exponent relation on the coefficients. The remaining factors are the twisted
block products, where the conjugation identity holds componentwise.

`blockCoverLift` applies the comparison to the ambient cocycle to such an assembly.
`blockCoverLift_conj` transports the conjugation identity through this homomorphism.
On the determinant-power tuples, `coveredLeviPowerEquiv_projection` identifies the
lift with the projection through the quotient that multiplies the coefficients of
the separate block covers.

The conjugation formula is the determinant-power case of the block commutator
identity. [Kaplan–Lapid–Zou, (4.3d), p. 1062](https://doi.org/10.1090/ert/659)
