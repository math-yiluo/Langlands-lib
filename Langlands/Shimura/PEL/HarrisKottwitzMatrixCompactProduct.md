# The matrix compact complement and its exponentials

The multiplier-one signature product appears in Section 1 of Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*
(1992), printed p. 655. The compact complement consists of those elements
whose distinguished coordinate is the identity.

`harrisMatrixCompactComplementProductEquiv` identifies this complement with
the product of the ordinary unitary matrix groups at the positive-definite
places. Projection takes the individual matrix entries in the product.
The inverse inserts the identity at the distinguished place and uses the
given unitary matrices elsewhere. The signature adjoint at every
positive-definite place is ordinary conjugate transpose.

`HarrisMatrixCompactExponentialStatement` says that each complement element
is the value at one of a real-form exponential with zero distinguished
Lie coordinate. The proof chooses a skew-Hermitian logarithm of each
positive-definite coordinate using `ComplexSphericalLieGroup.exists_skew_exp_eq`.
With the distinguished Lie coordinate set to zero, these logarithms form
a real-form Lie element. The matrix exponential computes each coordinate
separately, giving the original complement element.
