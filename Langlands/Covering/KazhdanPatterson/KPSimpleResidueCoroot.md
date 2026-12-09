# The canonical coroot in the simple residue lift

Let \(F\) be a field and consider a central extension of \(\mathrm{GL}_r(F)\) with coefficients killed by \(n\), where \(n\) is nonzero in \(F\). Write \(W(a)\) for the signed Weyl word and \(L(a)=W(a)W(-1)\) for the canonical coroot. The statement `KPLocalWeylRootLiftInvMulStatement` and theorem `kpLocalWeylRootLift_inv_mul` give the equality in the cover
\[
W(1)^{-1}W(a)=L(a^{-1}).
\]
For the finite simple residue lift \(\gamma_a=g^{-1}W(a)\), `kpSimpleResidueChangeLift_eq_mul_coroot` gives \(\gamma_a=\gamma_1 L(a^{-1})\). This rewrites the diagonal lifts in the residue expansion of Kazhdan and Patterson, *Metaplectic Forms*, pp. 65–66, using the canonical coroot and one factor independent of \(a\).

The proof uses the independence of the \(n\)-th power of a lift from its central coefficient. Inversion and monomial conjugation therefore carry the canonical root lifts to the root lifts given by the corresponding matrix operations. In particular \(W(-1)=W(1)^{-1}\). Put \(X=x_{ij}(a^{-1})\) and \(Y=x_{ji}(-a)\), where each \(x\) is a canonical root lift. Conjugation by \(W(a^{-1})=XYX\) carries \(X\) to \(Y\), giving \(XYX=YXY\) by cancellation. Conjugation by \(W(-1)\) carries the three factors of \(W(a)\) to the word \(YXY\). Multiplying by \(W(-1)\) on the right yields \(L(a^{-1})\).
