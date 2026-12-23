# Splitting coordinates for the nonsplit real orthogonal group

`ClassicalForm.EvenLift.read m` expresses elements of `evenO m false ℝ` in the complex hyperbolic basis used to compute the pinned action in AGIKMS, §1.7 and Appendix A.3. This is a coordinate comparison derived from the form matrices and the splitting basis of `EvenOrthogonal.MatrixModel`.

The definite real plane in `evenGram m false ℝ` has Gram matrix $I_2$. Multiplying its two basis vectors by $\sqrt{2}$ gives the normalization $2I_2$ of `gramUnit` with discriminant parameter $-1$. Thus `basis m`, the product of this diagonal scaling with `wingBasis` for $i=\sqrt{-1}$, satisfies $W^t J W=J_{\rm split}$ by `wingBasis_transpose_mul_mul`.

`changeBasis` sends $x$ to $W^{-1}x_{\mathbb C}W$. The equality $x_{\mathbb C}W=W\,\mathrm{changeBasis}(x)$ yields both `changeBasis_mem` by cancellation of the two basis factors in the form equation and `read_det` by cancellation of their determinants. Injectivity of the scalar embedding reflects the equations back to the real field. The diagonal reflection commutes with the scaling, so `epsilonMatrix_mul_wingBasis` gives `read_epsilon`.

For `read_block` the two middle coordinates must have equal labels. The support of both $W$ and $W^{-1}$ lies on the diagonal and within the middle plane. Both are therefore block diagonal for those labels. Closure under multiplication gives the block condition in both directions, using injectivity once again for the real entries.
