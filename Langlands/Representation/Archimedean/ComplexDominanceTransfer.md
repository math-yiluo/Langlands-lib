# Matrix coefficient transfer for complex standard constituents

Consider a quotient of the standard principal series with inducing data `es` and a presentation of the same quotient as a quotient of a stable subspace of the standard series with data `ds`. The integration pairing with the series of inverse characters identifies compact-finite functionals on each standard series. The proof uses separation by the pairing and the finite-dimensionality of the compact isotypic components.

A dual vector for `es` that annihilates the kernel defines a functional on the common quotient. Surjectivity makes pullback injective, so compact finiteness of the pullback implies compact finiteness of the functional. Composing with an equivariant projection onto the stable subspace and its quotient map gives a compact-finite functional on the standard series for `ds`, hence a representing dual vector.

The relation that two standard vectors have the same image in the quotient is closed under compact translation and right differentiation. The pairing identity at the identity element therefore extends to every group element by `ComplexReverseTransfer.matrixCoefficient_eq_of_rel`. Invariance of the integration pairing gives the coefficient in the form where the dual vector is translated. This argument adapts the real principal series transfer to complex phase-power characters.
