# Square-zero unipotent curves in similitude groups

A square-zero tangent `X` that changes sign under the involution gives
an additive subgroup in the multiplier-one group. Its point at `t` is
`1 + tX`, with inverse `1 − tX`. This follows from multiplying the two
linear expressions and using `X² = 0`. The same calculation gives
the addition law and commutes with changing the coefficient algebra.

`squareZeroPolynomialPoint` extends the direction to the polynomial
ring and uses the variable as parameter. Evaluation gives the original
subgroup. Its jet at `t` is the product of the value at `t` and the
intrinsic tangent point `1 + εX`. This gives the hypotheses of the
polynomial stability results in `AlgebraicCurveCoefficients` directly
on the similitude group.

Over an infinite coefficient field `S`, if every scalar point at a
parameter in `S` fixes a vector, every polynomial action coefficient on
that vector is constant. Its first-order value at zero shows that the
tangent annihilates the vector.
