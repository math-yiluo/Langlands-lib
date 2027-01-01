# Angular determinant of a real unitary parameter

Let $D$ be `UData N` in `Langlands.Endoscopy.Real.TemperedParameter.Unitary`, with residual weights $m_l$ and blocks $(k_j,\nu_j)$. Define `unitaryCentralWeight D` by
\[
 w(D) = \sum_l m_l + \sum_j 2k_j.
\]
For $N>0$ and any bounded unitary group parameter $\psi$ equivalent to `D.parameter`, `unitary_angular_det` proves that the determinant of the matrix component of $\psi(z)$ is $z^{w(D)}$ for $z\in W_{\mathbb C}$ of absolute value one.

On $W_{\mathbb C}$ the action on the dual group is trivial. Taking determinants in the conjugacy relation and cancelling the nonzero determinant of the conjugating matrix proves invariance. The restriction formula `UDatum.restriction_toSection` gives a diagonal matrix for the block parameter. Reindexing does not change the product of its entries. Each residual coordinate contributes $z^{m_l}$, and each pair contributes $z^{2k_j}$ since the norm characters in the pair cancel and both angular characters are $z^{k_j}$.

Given $x\in\mathrm{Fin}(N)$ with `Fin N` a subsingleton, `unitary_line_ranks` deduces from the rank equation that there is just one residual coordinate $l$ and no pair. In that case `unitary_line_value` identifies the $(x,x)$ entry itself with $z^{m_l}$, since it is the determinant. This is the parameter side of the compact coordinate calculation for the unitary same-Levi integral of AGIKMS, arXiv:2410.13504v3, Appendix A.6, p. 151. The formulas are internal consequences of the monomial parameter construction.
