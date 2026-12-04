# The coordinate jet of a real similitude exponential

The exponential curve of a real Lie element \(X\) goes through the
identity. After passing to complex coefficients its dual-number point
has underlying unit \(1+\varepsilon X\) and multiplier
\(1+\varepsilon c\), where \(X+X^*=c\cdot 1\). This is the tangent point
used by the coefficient Lie action.

`coefficientCoordinateJet_pointsExp` computes the derivatives of the
matrix coordinates by composing the real exponential with real-linear
functionals. The inverse curve uses \(-X\). The multiplier and its
inverse are the ordinary real exponentials of \(tc\) and \(-tc\).
The coordinate projection of the dual-number point gives the same
constant and linear terms in all four cases.

`hasDerivAt_pair_coefficientRepresentation_pointsExp` applies the
algebraic orbit derivative to this jet. It computes the scalar derivative
after any complex-linear functional on the coefficient module.
