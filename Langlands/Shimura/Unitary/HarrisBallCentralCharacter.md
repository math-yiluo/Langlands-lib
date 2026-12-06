# Scalar matrices in the dual Levi ball model

The total polynomial degree equals the sum of the highest-weight coordinates.
The proof interchanges the sums over columns and leading minors, then counts
the columns of each leading minor.

A simultaneous scalar \(u\) on the positive block and the negative line
acts on the dual Levi model by \(u\) to the power
`ballLeviDualScalarExponent e s k`, which equals
\(k+\sum_j(s-\operatorname{hwWeight}_j)\)
(`ballLeviDualScalarExponent_eq_sum`).

Assume \(k-s\ge r+1\), so that the dual Levi section weight is defined. Let
\(g\) be an element of the norm-one unitary group whose matrix at the
distinguished place is \(u\) times the identity. Then
`ballUnitaryPolynomialAction_dualLevi_scalar` shows that \(g\) acts on the
weighted polynomial closure by multiplication by \(u\) to the same exponent.
The scalar matrix fixes every point of the ball, and the reflection cocycle
at every point of the open ball equals the scalar matrix itself, so the
action on each section is multiplication by the fiber scalar.
