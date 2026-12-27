# Dual Tits lifts and the diagram action

`ClassicalAdjointLift` constructs the representative `dualLift k a` attached
on the dual side to the same signed permutation `a` as in the relative Weyl
sets of `ClassicalTits.Levi.Relative`. The conventions are those of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.2 and 1.7 and Appendices A.3 and A.6. The dual group
acts in the coordinates of `ClassicalAdjointParameter`. In particular a
symplectic group has odd orthogonal dual and an odd orthogonal group has
symplectic dual.

## Matrix and weights

`dualPerm k a` is the occupied row of each column. The entry there is
`ClassicalTits.coeff k.dual ℂ a`, a unit by `BC.Transporter.coeff_ne`. For
`a.valid k`, `dualLift_val` gives the matrix `ClassicalTits.matrix k.dual ℂ a`.
The predicate `ClassicalForm.Pinned` in `dualLift_pinned` identifies this
matrix for every reduced word of the connected part, followed by the component
matrix. This uses the same convention as `ArchimedeanTits` and
`ArchimedeanEvenTits`, applied in the dual kind. The coordinate weights are
transported by `a.act` as proved in `weight_dualPerm` by considering left,
reversed and middle coordinates separately.

For each nonlinear kind, `dualLift_isometry` uses the products of the
coefficients on a pair of opposite coordinates to verify preservation of
`gram`. In even orthogonal type `dualLift_even_det` gives the determinant
as `(-1)` to the number of sign changes. In the symplectic dual, the product
of the two coefficients on an opposite pair is negative exactly at a flip.
Thus the product of all coefficients cancels the permutation sign
(`dualLift_odd_det`). For the odd orthogonal dual the determinant is one by
`BC.Transporter.det_odd`. Together these give `dualLift_mem_iff`, membership
in the connected dual group exactly when `outside k a` is false.

The special case `dualLift_swapLast`
identifies the representative of the outer involution with `middleUnit` by
`Even.matrix_swapLast` and `Even.componentMatrix_swapLast`. It is the
exchange of the two middle coordinates in positive rank. `dualLift_commutes`
uses `Even.Extended.matrix_commutes` to show that the lift commutes with this
exchange when the last axis stays last, in particular for `FullRelative`
with an extended source Levi.

## Rationality for the diagram action

For a relative lift between Levis with the same form, `dualLift_fixed`
proves that `twistUnit` fixes the lift. In the nonsplit even case, equivariance
of the signed action with the last sign change forces the permutation to fix
the last index, so `dualLift_commutes` applies. In the unitary case, testing
equivariance on the vector of coordinate indices shows that the permutation
commutes with reversal. The type A representative equals the signed permutation
of `ClassicalForm.linearTits_pinned`. Its entries are real, so the isometry in
`ClassicalForm.unitaryTits_mem` gives `Uᵀ J U = J` for `J = unitaryGram n`.
As `J⁻¹` is a scalar multiple of `J`, this yields `J (U⁻¹)ᵀ J⁻¹ = U`.
The split case follows by definition.
