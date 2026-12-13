# Extension of scalars for block similitudes

For a family of supports stable under the antidiagonal adjoint, `AdjointPattern.baseChangeIso` identifies the pullback of its group along $R\to S$ with the group of the same pattern over the coefficient rings $S\otimes_R E_w$. The basis on each coefficient ring comes from extension of the chosen basis over $R$. The identification uses the entrywise equivalence `piBaseChangeEquiv` and its compatibility with the adjoint.

`baseChangeIso_inclusion` proves compatibility with inclusion of supports. `baseChangeIso_diagonal` gives the corresponding square for the projection from the upper triangular group of a block shape to the diagonal group. Both use `presentedBaseChange_naturality`. On matrices of the form $1\otimes x$, inclusion leaves each entry unchanged, and diagonal projection keeps $1\otimes x_{w,ii}$ on the diagonal and sends the other entries to zero.
