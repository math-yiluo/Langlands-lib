# Evaluation of the compact tensor at the two identities

`compactOppositeCoefficientAt_eq_coefficientTensorMap` compares the evaluation
in the opposite-intertwining coefficient with the evaluation through
`compactProductTensorEquiv`. Both evaluations take a pure tensor to the tensor
of its two values at the identity. The two linear maps therefore agree by
tensor extensionality, and applying the Levi coefficient gives the equality.

`coefficientTensorMap_fiberEval_eq_compactOppositeCoefficientAt` uses
`compactEval_compactTensorEquiv` to evaluate the product section in its fixed
compact model. Removing the unramified twist from the value leaves the scalar
character at the Levi element, by `coefficientTensorMap_twist`. At the trivial
character this scalar is one.

`coefficientTensorMap_conjugateValue` transports the Levi coefficient by
inverse conjugation. On pure tensors the vector and underlying dual
functional are unchanged. The conjugate representation acts by the
original representation at the inverse conjugate of the Levi point.

`coefficientTensorMap_targetFiberEquiv_eval` applies this identity to
conjugation by the identity in `CoefficientFiber.fiberEquiv_eval`. The
inducing isomorphism in `WeylComparison.targetFiberEquiv_eq` preserves
the coefficient of the evaluated tensor by `coefficientTensorMap_congr`.
The conjugate, unitary, and transported parameters all preserve one.

These are internal evaluation identities for the compact realization of the
coefficient in Waldspurger VI.4.1(ii), printed pp. 311 and 313. The source is
`waldspurger-2003-plancherel`.
