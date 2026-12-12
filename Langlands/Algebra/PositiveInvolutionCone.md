# The trace metric on positive units of a real algebra

For a finite-dimensional real algebra with a positive involution $\sigma$,
`AlgebraInvolution.PositiveCone` is the positive definite part of the range
of the regular representation on units. `AlgebraInvolution.positiveConeEquiv`
identifies that cone with the algebra units whose regular matrices are
positive definite. Its metric is inherited from the real positive matrix
cone. The matrix distance is the affine-invariant distance in Moakher,
*A Differential Geometric Approach to the Geometric Mean of Symmetric
Positive-Definite Matrices*, §2.3, printed pp. 738–739.
[Published paper](https://doi.org/10.1137/S0895479803436937)

A matrix unit belongs to the regular image if both it and its inverse
belong to the linear image of the algebra. Faithfulness of left
multiplication lets Lean lift the two inverse equations to the algebra.
The linear image is closed because it is finite-dimensional, so this
criterion gives closedness inside the matrix units. The regular
representation carries $\sigma$ to transpose. The matrices of positive
real powers and their inverses lie in the linear image by polynomial
interpolation on the spectrum. These facts give completeness, the
semi-parallelogram law, and the isometric congruence action by the units
through `PositiveMatrix.SubgroupCone`.

`AlgebraInvolution.positiveCone_dist_sq_eq_trace` lifts the logarithm
of $P^{-1/2}QP^{-1/2}$ to a self-adjoint element $x$ of the algebra and
identifies the squared distance with $\operatorname{Tr}(L_{\sigma(x)x})$.
The lift again uses interpolation, and the norm identity follows by
expressing the trace of left multiplication in the regular basis.
