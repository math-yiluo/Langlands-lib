# The central cover of a signature unitary group

The determinant of a matrix preserving the signature form has modulus one.
`signatureDeterminant n r` takes values in `Circle`, and its kernel
`signatureDetOne n r` is the determinant-one signature group.
`signatureCircleScalar n r` sends the circle to scalar unitary matrices.
Their determinants are the `n`th powers of the corresponding scalars.

The homomorphism `signatureUnitaryCentralCover n r` multiplies the scalar
matrix and the determinant-one point. If `0 < n`, it is surjective. A
circle element with the desired `n`th power is obtained by dividing the
argument of the determinant by `n` and applying the circle exponential.
Dividing the original matrix by that scalar gives determinant one.

An element of the kernel is a pair consisting of an `n`th root of unity
`z` and the scalar matrix given by `z⁻¹`. Such pairs are central, and the
first coordinate injects the kernel into the complex roots of unity of
order dividing `n`. This makes the kernel finite for `0 < n`.

The criterion `existsUnique_signatureUnitary_action_iff` applies to commuting
homomorphisms from the circle and the determinant-one group to a common
target group. Their product factors uniquely through the signature
unitary group exactly when the two homomorphisms agree on the scalar
`n`th roots of unity. This is a group-theoretic criterion, proved by
factoring through the kernel of the cover.

The cover and the compatibility test are derived from the signature matrix
equations. For the Harris signatures they give the central compatibility
condition for using determinant-one factors in the packet calculation of
Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), printed pp. 655 and 659.
[Original article](https://doi.org/10.1007/BF02100620)
