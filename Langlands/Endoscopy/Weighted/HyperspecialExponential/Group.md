# Detecting integral points by the adjoint representation and characters

`IntegralExponential.mem_integralPoints` is an auxiliary criterion for a
connected reductive group over a characteristic-zero nonarchimedean local
field \(F\), with a reductive model over \(\mathcal O_F\). Choose coordinates
for the adjoint representation in which the model's integral points act by
integral matrices. If the matrices of \(g\) and \(g^{-1}\) in these coordinates
are integral and every rational character takes a value of absolute value
one on \(g\), then \(g\) belongs to the model's integral points.

The proof considers the subgroup \(L\) defined by these two matrix conditions
and membership in `Plancherel.rationalCommonNormKernel`. It contains the
integral points by the coordinate assumption and compactness. The matrix
image of \(L\) is algebraically bounded, since the entries of the matrices
and their inverses are bounded by one. `IntegralExponential.kernel_eq_center`
allows `isAlgebraicallyBounded_adjoint_image_of_kernel_eq_center` to transfer
the bound to the adjoint quotient. The bounded preimage theorem
`isAlgebraicallyBounded_adjoint_preimage_inter_normKernel` then bounds \(L\)
itself. Its closure is a compact subgroup, so `IntegralModel.maximalCompactStatement`
identifies this closure with the integral points. The desired inclusion
follows.
