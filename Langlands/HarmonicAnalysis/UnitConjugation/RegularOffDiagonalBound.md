# A discriminant bound for the inverse off-diagonal commutator

Let \(A\) be a finite-dimensional normed algebra over a complete nontrivially normed field \(F\). Fix an idempotent \(e\) of \(A\) and a compact subset \(K\) of its centralizer, the Levi algebra. `regularOffDiagonalBound` proves `RegularOffDiagonalBoundStatement F A e`: there is one constant \(C\ge 1\) such that for every \(Y\in K\) that is regular in \(A\), meaning \(Y\in\) `regularSet F A`, and every off-diagonal vector \(z\), one has \(\|\eta(Y)\|\,\|z\|\le C\,\|[Y,z]\|\). Here \(\eta(Y)\) is `adjointEta F Y`, the distinguished coefficient of the adjoint characteristic polynomial of \(Y\) on \(A\), which is nonzero by regularity in \(A\), and the subspaces carry the norms induced from \(A\).

The characteristic polynomial of the ambient adjoint action factors into its Levi and off-diagonal characteristic polynomials. The off-diagonal action is invertible at an ambient-regular Levi point. Thus the distinguished coefficient of the product is the corresponding Levi coefficient times the constant coefficient of the off-diagonal polynomial. The absolute value of that constant coefficient is the norm of the determinant. The Levi coefficient and the matrix adjugate of the off-diagonal action vary continuously on the compact set. Multiplying the adjugate by the commutator matrix gives the determinant times the identity, yielding the uniform estimate.

This is a Lie algebra version of the inverse off-diagonal bounds used in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §4, Lemma 46.

`RegularOffDiagonalBoundProperty` gives the underlying proposition before the additional typeclass hypotheses of `RegularOffDiagonalBoundStatement` are imposed.
