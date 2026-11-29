# The adjoint defect at corresponding regular elements

For `g` in `GL_n(F)` and the corresponding regular unit `z` of a central
division algebra `D`, the reduced characteristic polynomial of `z` is the
characteristic polynomial of `g`. `exists_corresponding_matrix_chart` extends
scalars to a finite splitting field of `D`. The two resulting matrices have
the same separable characteristic polynomial, so one conjugation makes the
division chart send `z` to the image of `g`.

The scalar extension of the defect `x ↦ z x z⁻¹ − x` is thus conjugate to the
ordinary matrix defect over the splitting field. Injectivity of scalar extension
gives disjointness of kernel and image on `D`, and rank-nullity gives
complementarity. Exactness of tensor product over a field preserves the
dimension of the kernel. Conjugacy and injectivity on polynomial coefficients
give equality of the original defect characteristic polynomials.
`det_projection_sub_of_corresponds` applies the determinant formula for a split
kernel and image to read the discriminant from the coefficient at index `n`.

This is the equality of the Weyl weights at corresponding elements on which
the comparison of elliptic torus terms in Badulescu 2002, §6, pp. 745–746
rests. The source defines the weight as the normalized absolute value of the
determinant of `Ad(g⁻¹) − Id` on the quotient by the centralizer Lie algebra.
