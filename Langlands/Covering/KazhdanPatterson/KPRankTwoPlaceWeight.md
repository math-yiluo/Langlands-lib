# Place contributions to the rank-two split weight

Let $s$ interchange the two basis vectors and let $z_v$ be the contribution of the place $v$ to the normalized Iwasawa height in simple coroot units. Define `placeSplitWeight` by
$$w_v(x)=z_v(x)+z_v(sx).$$
It is continuous and depends only on the component of $x$ at $v$. For maximal compact Iwasawa data the two sums of local heights give `hasSum_placeSplitWeight`, with sum `splitWeight`. The union of the two exceptional sets of places for a compact set and its translate by $s$ is finite, so the local weights vanish uniformly outside finitely many places on that set.

The invariance under left multiplication by a diagonal matrix holds at each place. Indeed, `placePart_diagonal` expresses a diagonal matrix through the split torus, projects the torus point to a single place and reads off its coordinates. Thus if $a$ is diagonal so is $b=\pi_v a$. For every $x$ the sum over $j$ of $w_j(bx)-w_j(x)$ vanishes by global diagonal invariance. Every term with $j\ne v$ vanishes by locality. The term at $v$ is therefore zero as well, and $bx$ and $ax$ have the same component at $v$.

For a fixed cutoff translation, `placeSplitOrbitWeight` evaluates this weight at `translatedBase` on the determinant norm-one group. Diagonal invariance allows it to descend to the left quotient by `ordinaryDiagonal`. Continuity and the summation identity with sum `splitOrbitWeight` descend by the quotient map.
