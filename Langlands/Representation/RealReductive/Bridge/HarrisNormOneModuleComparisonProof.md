# Differentiation for the restricted Harish-Chandra modules

The linear equivalence on finite vectors comes from equality of their submodules.
For the algebraic coefficient, the equivalence first identifies the Harish-Chandra
space with the whole Hilbert realization and then applies the given coefficient
identification. The equations for the compact action follow by evaluating both
actions at the underlying similitude point.

For a real Lie direction, the derivative of the restricted Hilbert action is the
one in `RealRepresentation.differentiates`, since the given exponential comparison
identifies the orbit curves. For the algebraic coefficient, composing a linear
functional with the coefficient identification gives a continuous linear functional
on its finite-dimensional Hilbert realization. The two scalar derivatives are equal
by `hasDerivAt_pair_coefficientRepresentation_pointsExp` and uniqueness of the
real derivative. Separation by linear functionals gives equality on coefficient
vectors. Complex linearity extends both derivative comparisons from real directions
to the complexified Lie algebra.
