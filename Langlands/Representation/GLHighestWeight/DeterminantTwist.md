# Determinant twists of the polynomial highest weight model

For a decreasing integral weight on each general linear factor,
`weightExponents` takes adjacent differences and uses zero at the last
position. `weightShift` records the last coordinate. Telescoping the
differences recovers the original weight as the polynomial weight plus
the shift.

The action `hwTwist` multiplies the polynomial model `hwEval` by the
product of the determinants raised to the corresponding shifts. The
determinants are units, so all integer shifts give actions over
commutative rational algebras. The action commutes with coefficient maps.
Its simultaneous scalar exponent is the polynomial degree plus the sum of
the determinant exponents with their matrix sizes as multiplicities.

On a square-zero perturbation of the identity a determinant contributes
the trace. The differential `hwTwistLie` thus adds a scalar trace
term to `hwLie`. Conjugating a square-zero perturbation and comparing
its dual-number coefficient proves the conjugation identity for this
differential. The polynomial highest weight vector acquires the shifted
weight for the upper triangular group and Lie algebra actions. Over
characteristic-zero fields, the determinant character is invertible
and the trace term already preserves every submodule, so irreducibility
follows from the corresponding polynomial action in each case.
