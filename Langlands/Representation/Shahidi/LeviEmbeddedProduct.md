# Multiplication of local coefficients for an embedded generic representation

`EmbedsInTwoBlockProduct` means that the representation admits an injective intertwiner into the normalized product of the specified blocks. The product can be reducible.

`firstPastPairCoefficient_multiplication_embedded` proves the multiplication identity for the Levi-stabilized local coefficient with a generic first factor and a generic second factor embedded in a product of two generic representations. The character has conductor zero, the scalar intertwining measure is self-dual, and the same scalar Jacquet measure is used for both orientations and all three coefficients. The representation universe is `max uF uV`.

The proof extends the comparison in `CoarseCoefficientMultiplication`.

* A nonzero Whittaker form on a representation of Whittaker type remains nonzero on the embedded generic representation. Indeed, a nonzero form on the latter extends and its extension must be proportional to the given form.
* `leviRectangularLocalCoefficient_of_embedded` lifts the coefficient to the ambient representation when the exchange has a rational presentation and the blocks have central characters. For every choice of forms the restrictions give a nonzero test, so the single-test criterion applies.
* For a product of two real determinant twists, `CoarseProductPresentation` gives the presentation and convergence. The lifted coefficient and the two coefficients for the individual factors yield the scalar identity of `WhittakerTypeCoarseScalar`. The rational identity follows by the same spectral shifts as for an irreducible product.
* At zero exponents the product equivalence transports both the embedding and the product central character. The two rational rescalings are the identity.
