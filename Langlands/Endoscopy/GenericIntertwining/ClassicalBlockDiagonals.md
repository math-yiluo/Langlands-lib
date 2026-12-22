# Diagonals of the standard dual, mixed and signed square blocks

`ClassicalBlockDiagonalsStatement` supplies the matrix calculation for the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean case is separate. The formulas are derived from the Library's nonarchimedean parameter operations `dualL`, `mixedL` and `squareL`. The latter two form the blocks used in `ArthurNormalization.BlockPairs`.

Fix a nonarchimedean parameter $X$, an element $x$ of the parameter group and a triangularization $X(x)=CUC^{-1}$ with diagonal $u_i$. For a matrix $A$, `ArtinBlocks.IndexedDiagonal A d` means that $A$ admits an upper triangular form together with a bijection from its diagonal positions to the labels of $d$, matching the entries. Thus multiplicities are retained even when values coincide.

* Every parameter in the class of the dual has indexed diagonal $u_i^{-1}$ at $x$.
* If $Y(x)=DVD^{-1}$ with upper triangular $V$ of diagonal $v_j$, the block $X\otimes Y^\vee$ has indexed diagonal $u_i v_j^{-1}$ on all ordered pairs $(i,j)$ of the two index sets.
* For $\delta^2=1$, the signed square of $X$ has indexed diagonal $u_i u_j$ on `ArtinBlocks.SquareIndex`. The labels are the pairs $i<j$ and, for $\delta=1$, also the pairs $i=j$.

The triangularization is at the single specified element. No simultaneous triangularization of the group is required.
