# The two sign blocks of a marked alternant

Let $u$ index the signs of a finite list of weights $k$ and $v$ the signs of a list of coordinates $t$. Fix a permutation $p$ with $v\circ p=u$. Separate the weights into $I_+=\{j:u_j=1\}$ and $I_-=\{j:u_j\ne1\}$ and write $L_d,R_d$ for `SignBlock.alternant` on these two subtypes with weights $k_j$ and coordinates $t_{p(j)}$. For a sign $d$, each is a [parity alternant](ProductRealRotationDeterminant.md) with flip product $d$. The definition `SignBlock.blockSum` gives

$$
 L_1 R_d + L_{-1} R_{-d}.
$$

The theorem `SignBlock.parityDet_blocks` states that the projected determinant $A_d(u,v;k,t)$ equals this sum times $\operatorname{sgn}(p)$. This identity holds for arbitrary complex $d$ using the determinant definitions. Its interpretation as a sum over inversions of prescribed parity requires $d=\pm1$.

## Proof by determinants

In the matrix `SignBlock.matched` permute the coordinate rows by $p$. The determinant picks up $\operatorname{sgn}(p)$, which is its own inverse. The resulting matrix has the same sign list $u$ on both axes, with coordinates $t\circ p$. Reindex both axes by `Equiv.sumCompl` for $u_j=1$. The cross entries vanish, and the entries within each block are unrestricted since every negative sign equals $-1$. Taking the determinant of the resulting block diagonal matrix gives `det_matched_self`. Apply that calculation to the two determinants in `parityDet`. Expanding the products $L_1 R_d+L_{-1}R_{-d}$ cancels the mixed terms and gives the same projection. The argument also works with an empty block.

## Sum over assignments

Use a chamber $C$ with $s.\mathrm{NO}=2(m+1)$, a move $a$ and its flip product $d$. Reindex the sign lists in chamber order. For any matching $p$, `Chamber.placedBlocks` is the signed block sum above at $C$'s weights. The theorem `Chamber.signFibre_blocks` identifies it with the [sign fibre](ProductRealRotationFibre.md) for $u,v$. This proves independence of the matching permutation once its sign is included.

Take one such permutation $p_v$ for every assignment $v$ with the same positive count as $u$. These choices exist by `exists_matching_permutations`, using `exists_planeOrder` on each $v$. For a marking $r$ of the signature of the reference signs $z$, `Chamber.markedAlternant_blocks` computes the [marked numerator](ProductRealRotationAlternant.md) at spectral weight $y\mapsto\lambda_y([u])$ as

$$
 \sum_{v\in\mathrm{RotationSigns}(u)}
 \frac{\langle r,v\rangle}{\langle z,u\rangle}\operatorname{sgn}(p_v)
 \big(L_1 R_d + L_{-1} R_{-d}\big)_{p_v}.
$$

Here $\langle\cdot,\cdot\rangle$ is `signLabel`. Restrict the sum of `markedAlternant_representatives` to equal positive counts by `signFibre_zero`, pass to the corresponding subtype and apply the factorization term by term. This keeps complementary assignments separate when the block sizes agree. The identity concerns the numerator. It makes no assertion about endoscopic transfer factors or normalized packets.
