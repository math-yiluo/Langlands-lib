# Evaluation in stages for the adjacent integral

In the adjacent step of the standard integral for Mœglin and Waldspurger,
§I.1, the signed inverse Weyl lift and the inversion radical lie in the
Levi obtained by merging the two exchanged blocks.
`adjacentInversionLeviPoint` takes the inverse of the block-diagonal
embedding on their product, so it is a point in the product Levi.

`adjacentInductionEquiv` applies `Parabolic.orderedRefinementInductionEquiv`
to this merger. The inverse formula restricts the translated section to
the merged Levi and multiplies by the inverse of its outer half-modulus.

`leviHalfModulus_adjacentInversionLeviPoint` evaluates that character.
The lift is fixed by inverse transpose. Its diagonal blocks therefore have
determinants of absolute value one. The radical and its diagonal blocks
are upper unitriangular, so their determinants are one. Multiplicativity
gives the outer half-modulus at the product.

`intertwiningIntegral_adjacentStages` substitutes this pointwise
evaluation formula into `intertwiningIntegral_adjacentRectangle`. The
half-modulus is one along the integration points. The weak integral uses the same rectangular Haar
and takes values in the source tensor order.
