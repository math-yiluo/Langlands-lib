# Evaluation and first-order jets of complex-valued real curves

The complex-valued functions of a real variable that are differentiable at
zero form a complex algebra under pointwise operations. Evaluation at any
real parameter is an algebra homomorphism. The value and derivative at zero
also define an algebra homomorphism, with target the dual numbers. The
multiplication identity is the product rule, since the square of the
infinitesimal coefficient vanishes.

`ComplexCoefficientCurve.hasDerivAt_tensorEval` gives the same comparison
for scalar coefficients on a tensor extension. It follows by tensor
induction from the product rule with one constant factor. The construction
implements the first-order interpretation of the action on dual-number
points used in `AlgebraicDifferential`.

For an algebraic representation and a point over the curve algebra,
`hasDerivAt_act_pointsMap` applies naturality first to the evaluation
homomorphisms and then to the jet homomorphism. It expresses the
derivative of a scalar matrix coefficient as the infinitesimal component
of the action on the dual-number point.
