# Scalar norms on covered block tensors

`blockScalarPowerLevi` places a tuple of scalar \(e\)-th powers in the
blockwise determinant-power subgroup. Each determinant is the \(e\)-th
power of the determinant of the corresponding scalar. Any lift of a
scalar \(e\)-th power in one block is central when the coefficient
group has exponent dividing \(e\). Commutators of a lift of the scalar
lie in the central kernel, so its \(e\)-th power is central. A different
lift of that power differs by the central kernel.

On the determinant-power subgroup a central element of the covered
Levi is the image of a tuple of block lifts. If those lifts act by
scalars on the block representations, their external tensor acts
by the product scalar. A nonzero vector in the image of the tensor
intertwiner provides an eigenvector in the realized metaplectic
tensor. Its eigenspace is a subrepresentation because the element
is central. Irreducibility makes the entire representation equal
to that eigenspace, so the scalar modulus is the product of the
block moduli.

The transfer of the eigenvalue equation from the restriction to the
covered Levi is the general statement `restrictSubgroup_hom_eigen`. If a
vector satisfies an eigenvalue equation for an element of a subgroup,
then its image under an intertwiner into the restriction of a
representation satisfies the same equation for that element in the
ambient group. The image can be zero, so it is an eigenvector only when
it is nonzero. In the main theorem it is nonzero, because the metaplectic
tensor predicate supplies a vector with nonzero image.

This is the determinant-power restriction used to define the
metaplectic tensor product in Kaplan, Lapid and Zou, §4.2: the
subgroups \(H_\beta\) of blockwise matrices whose determinants are
\(n\)-th powers (printed p. 1064) and the tensor (4.8) built from
Corollary 4.7 (printed pp. 1065–1066). It is applied to the central
block scalars in the Jacquet modules of Proposition 7.2.

The external-tensor scalar formula is `FiniteTensor.external_apply_of_smul`. [Central characters of tensor products](MetaplecticTensorProductCentralCharacter.md)
