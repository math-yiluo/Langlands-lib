# Diagonal coordinates of a complex Levi Cartan centralizer

For connected real points and a compact Cartan in the identity component of the zero Levi, `complexLeviCartanDiagonalHom` sends the complex Levi Cartan centralizer into the product of complex unit groups by taking the diagonal entries of the left regular action in the joint eigenbasis of `ParabolicLeviCartanDiagonal`. The associated lemmas show that the homomorphism is continuous and injective.

To recover the image from its polynomial equations, a diagonal matrix is converted to a linear endomorphism and evaluated at the algebra unit. Linear equations ensure that left multiplication by the lifted element gives the original matrix. The inverse matrix makes left multiplication invertible and supplies a two-sided inverse for the lifted element. Pulling back the centralizer's defining polynomials along the linear lift then places the resulting unit in the centralizer.

The connectedness theorem in `ParabolicLeviCartanConnected` makes the diagonal image connected. `DiagonalSubgroupMonomials` recovers the image from its integral monomial relations, and `DiagonalSubgroupCoordinates` gives forward and inverse monomials. The theorem `exists_complexLeviCartanCoordinates` transports this parametrization to a multiplicative equivalence with the centralizer.
