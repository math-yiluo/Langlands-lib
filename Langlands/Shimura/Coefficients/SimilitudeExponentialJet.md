# The coordinate jet of a real similitude exponential

The exponential curve of a real Lie element \(X\) goes through the
identity. After passing to complex coefficients its dual-number point
has underlying unit \(1+\varepsilon X\) and multiplier
\(1+\varepsilon c\), where \(X+X^*=c\cdot 1\). This is the tangent point
used by the coefficient Lie action.

`coefficientCoordinateJet_of_hasDerivAt` compares the algebra, inverse
algebra, and multiplier coordinates of a real curve with their values
at the dual-number point. Differentiating the reciprocal of the
multiplier gives the final coordinate. The real exponential satisfies
these derivative conditions in `coefficientCoordinateJet_pointsExp`.
Its inverse curve uses \(-X\), and its multiplier is the ordinary
exponential of \(tc\).

`hasDerivAt_pair_coefficientRepresentation_pointsExp` applies the
algebraic orbit derivative to this jet. It computes the scalar derivative
after any complex-linear functional on the coefficient module.
