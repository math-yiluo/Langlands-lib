# Tensor induction on the unitary root square

The module proves `unitaryAsaiDiagonal : UnitaryAsaiDiagonalStatement`, the signed diagonal of the Asai block in AGIKMS, Appendix A.6, Lemma A.6.1.

Use the position order on the square supplied by `AsaiLabels`. On and above the diagonal, mark precisely in odd unitary degree. Below the diagonal use the complementary mark. Transport transposition across the indexing equivalence. This proves `DiagramSigns`: transposition is an involution fixing exactly the diagonal, `AsaiLabels` identifies it with the Galois action on the lines, and the marks of $(i,j)$ and $(j,i)$ differ off the diagonal.

Put $x=w^{-1}$ and write $t_i=t(e_i)$. If $x$ belongs to the subgroup of the quadratic field, `asaiL_act` acts by the two factors at $x$ and $sxs^{-1}$. The ordinary formula in `unitaryTensorDiagonal` gives $t_i/t_{j^*}$ at $(i,j)$, the value on the corresponding coroot. The character $\eta$ is trivial at $w$ in this case.

Outside the subgroup the two factors are at $xs^{-1}$ and $sx$. Their product is the parameter matrix at $x^2$, whose labelled diagonal is $t_i^2$ by anti-invariance. The exchange formula in `unitaryTensorDiagonal` gives $\delta t_it_j$ on and above the diagonal, with the opposite sign below. Here $\delta$ is the negative of the pinned form sign, hence minus one precisely in odd middle degree. The middle and total degrees have the same parity. The lemma `UnitaryBlocks.outside_sign` shows that a quadratic character $\eta$ whose kernel is the subgroup takes the value $-1$ at $w$ when $w^{-1}$ lies outside the subgroup. Since $\eta(w)=-1$, the chosen marks give these signs, and $t_it_j=t_i/t_{j^*}$.

Finally `padicSignedArtin` takes this diagonal at the inverse lift in the parameter to the Weil action at $w$ on the specified equivalent pair.
