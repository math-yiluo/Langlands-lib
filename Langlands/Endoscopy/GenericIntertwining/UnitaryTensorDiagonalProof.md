# Weighted symmetric and alternating coordinates for tensor induction

`unitaryTensorDiagonal` proves `UnitaryTensorDiagonalStatement`, the two tensor diagonal formulas for the pure unitary blocks in AGIKMS v3, Appendix A.6, Lemma A.6.1: the ordinary tensor action, and the action exchanging the two factors with prescribed square roots $t_i$ and repeated eigenvalues allowed.

The proof sorts coordinates by a height. For each coordinate, on vectors vanishing in all higher positions, it suffices to show that the output there is the proposed scalar times the input. Applying this to the coordinate vectors proves upper triangularity and reads off the diagonal. The public lemma `UnitaryBlocks.Tensor.sorted` states this criterion for any linear coordinates $r$ indexed by a finite type with an integer height, and constructs the conjugating matrix by sorting the labels.

For the ordinary action take $A=CUC^{-1}$ and $B=DVD^{-1}$ with $U,V$ upper triangular. Use $Z=CPD^t$. In the new coordinates the action is $P\mapsto UPV^t$. The height of $(i,j)$ is the sum of the two triangular indices. Only the term $U_{ii}V_{jj}P_{ij}$ can contribute at this height when all higher coordinates vanish.

For the action with exchange, triangularize $AB=CUC^{-1}$ and put $D=BC$. The same substitution gives $P\mapsto\delta UP^t$. Write $g$ for the indexing bijection and abbreviate $t_{g(i)}$ to $t_i$, so $U_{ii}=t_i^2$. Use the coordinate

$$t_jP_{ij}+t_iP_{ji}\quad\text{if }g(i)\le g(j),\qquad t_jP_{ij}-t_iP_{ji}\quad\text{otherwise}.$$

The two coordinates at an exchanged pair recover both entries by addition and subtraction. At a fixed position the coefficient is $2t_i$. This proves injectivity, hence bijectivity in finite dimension. Since exchange preserves the height, vanishing of all higher new coordinates gives vanishing of all higher matrix entries. The output entry at $(i,j)$ is then $\delta t_i^2P_{ji}$. Substitution gives the required $\delta t_it_j$ or $-\delta t_it_j$ on the corresponding coordinate.
