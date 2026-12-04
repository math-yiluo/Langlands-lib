# Comparison coordinates of a central extension homomorphism

For extensions written by normalized central cocycles, a homomorphism inducing
the identity on the coefficient group determines a comparison cochain. Its
value at a base element is the coefficient coordinate of the image of the
chosen section at that element. `mapDataOfHom` proves the compatibility
formula by applying the homomorphism to a product of section elements. The
homomorphism defined by the resulting data is the original one.

For two comparisons inducing the same maps on the base and coefficients,
dividing their compatibility formulas gives the character `mapDataRatio`.
At a point where this character equals one the two homomorphisms agree.
This is the same ratio calculation as in the blockwise determinant-power
Levi comparison, without restricting the source to a Levi product.
