# Splitting the prime-local order over the geometric residue field

The geometric chart gives a map `orderReduction` of the order into a product of matrix algebras. `orderSplit` identifies the scalar extension of the order to the residue coefficient field with this product, assuming the centre is unramified at the rational prime. This is a linear algebra consequence of `orderReduction_span` and the two bases in the prime-local datum.

For `orderLift`, uniqueness of ring homomorphisms out of the prime-local integers gives scalar compatibility of any action into an algebra over the coefficient field. Tensor extension then sends a pure tensor to a scalar multiple of the given action. Applied to `orderReduction`, its range contains the spanning family. To prove injectivity, the rational basis and the geometric chart compute the dimension of the product in characteristic zero. The order basis has the same index type, and the dimensions of the matrix factors are independent of the field.

`splitAction` transports an extended representation along the inverse isomorphism. It recovers the given action on each reduced order element. Thus `orderGenerator_of_rank` applies `splitGenerator` to give a cyclic vector for the order whenever the first diagonal matrix unit in each factor has image of dimension equal to the matrix size.
