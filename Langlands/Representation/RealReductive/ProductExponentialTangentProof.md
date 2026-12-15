# Differentiating a product of exponentials

`productExponentialTangent` proves smoothness of the group product by induction on the number of factors, using the smooth exponential and multiplication. In exponential charts the complex adjoint is smooth to order one by the adjoint exponential formula used in `RegularFlagLiftProof`. Composition gives the assertion for the complex adjoint along the translated product.

For the group matrix, passage through the range equivalence identifies its value with the initial matrix times `prodExpVal` on the ambient basis vectors. The derivative of `prodExpVal` at zero is the basis sum. Left multiplication and `Basis.equivFun_symm_apply` yield the formula.
