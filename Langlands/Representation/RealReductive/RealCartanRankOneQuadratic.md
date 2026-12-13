# The constant quadratic operator on a rank-one exponential slice

The exponential chart Lie equivalence identifies the fixed Lie algebra
of ambient conjugation with that of tangent conjugation. This restricts
to `expChartFixedLieEquiv` by the equality of the two adjoint actions
in the chart. The pullback of the Harish-Chandra fixed invariant form
is symmetric and invariant for the ambient bracket. Its nondegeneracy
follows from the complementary orbit and fixed spaces at the base element.

`rankOneExponentialSliceCoordinates` transports the common Cartan kernel
and split triple coordinates to the fixed tangent Lie algebra.
The form in these coordinates is the orthogonal sum of its restriction to the
common Cartan kernel and the polarization of \(2c(uv+y^2)\), where
\(c=B(E,F)\ne0\).

`bilinFormLaplacian_rankOneExponentialSlice` applies the orthogonal
product calculation to the fixed tangent form. The central Hessian
contraction acts in the kernel coordinates, while the other summand is
\((2c)^{-1}(4\partial_u\partial_v+\partial_y^2)\) in the triple
coordinates. The formula holds pointwise on twice continuously
differentiable complex-valued functions.
