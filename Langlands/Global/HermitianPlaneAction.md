# Determinant of the hyperbolic plane action

For an algebra with involution τ, `planeAction` sends (y,z) to (gy, τ(g)⁻¹z) for a unit g. This preserves τ(y)z. Its determinant is one provided that left and right regular multiplication have equal determinants. Indeed the second component is conjugate by τ to right multiplication by the inverse of g, and its determinant cancels that of the first component.

`det_mulRight_eq_mulLeft` verifies this determinant hypothesis for a finite-dimensional simple algebra over a characteristic-zero field after extension to any commutative scalar algebra. The trace matrix in an extended basis is obtained by mapping the entries of the original regular trace matrix. Its determinant remains a unit. Right and left multiplications are adjoint for this form by associativity, so taking determinants and cancelling the trace determinant gives the equality. This extends the trace argument of `AdelicTracePoissonDilation` to general scalar extensions.

Over the reals the linear change-of-variables formula gives `measurePreserving_planeAction` for any additive Haar measure on the pair.
