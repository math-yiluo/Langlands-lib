# The complexified adelic trace form

For a matrix representation over a number field and a smooth affine
group of the given relative dimension, `traceForm_placeMatrix_complex`
identifies the complexification of the real form
\[
  B(X,Y)=\sum_{w\mid\infty}\operatorname{Re}
          \operatorname{tr}(d\rho_w(X)d\rho_w(Y))
\]
with
\[
  B_{\mathbf C}(x,y)=\sum_v c_v\operatorname{tr}(D_v(x)D_v(y)).
\]
Here the index \(v\) runs over the complexified places, \(c_v\) is
`traceWeight F v`, and \(D_v\) is `complexifiedMatrixDifferential`.
It is the complex-linear map obtained by taking the corresponding
coordinate of a tangent vector, applying the algebraic differential of
the scalar extension of the representation and removing the universe
lift. The identity requires no faithfulness or nondegeneracy hypothesis.

The calculation follows from `InfiniteAdelicTangentKernelBracket`,
`InfiniteAdelicComplexMatrix` and `InfiniteAdelicTraceWeights`.
`adelicTangentMatrix` uses the dual-number point over the infinite adeles.
The derivative of an entry at a completion is the projection of this
matrix by `matrixDifferential_realization` and continuous linearity of
the projection. On real vectors the complex differential evaluates
the same matrix by `kernelDifferential_complexifiedTangentCoordinates`.
Both evaluations commute with multiplication and trace. Applying
`sum_re_eq_sum_traceWeight` to the trace of the product therefore gives
`traceForm_placeMatrix_real`. Tensor induction in each variable extends
the identity to the complex bilinear forms.
