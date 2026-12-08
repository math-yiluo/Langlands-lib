# Differentiation on compact-finite vectors

`compactFiniteLieAction` differentiates an admissible Hilbert action on the
vectors finite under the Cartan fixed subgroup. The compact-finite smoothness
theorem `isSmoothVector_of_normCompactFinite_lieGroup` embeds these vectors
in the smooth space.

The chain rule for conjugation gives covariance of the real differential.
For a compact-finite vector, its compact orbit spans a finite-dimensional
space. The images of this space under derivatives for a real Lie algebra
basis span a finite-dimensional complex space containing the compact orbit
of each differentiated vector. The real Lie action on smooth vectors thus
restricts to the finite space, and `ComplexLieExtension.lie` complexifies it.

`hasDerivAt_compactFiniteLieAction` applies the manifold chain rule to the
orbit map. The identity exponential chart reads the initial velocity of
the curve from its derivative in the ambient real algebra.
