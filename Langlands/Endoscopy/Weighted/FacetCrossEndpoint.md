# Comparing depths by the determinant

`CrossEndpoint.depthShift r q` is $\sum_j(r_j-q_j)$ for two families
of rational depths indexed by the same finite type. It occurs when an
operator sends one diagonal filtration into another. In the source basis,
the bound at depth $d$ requires $v(x_j)\ge d-r_j$. In the target basis
it requires $v(y_i)\ge d-q_i$. Applying preservation of the bound at
$d=r_j$ to the $j$-th basis vector gives
$v(A_{ij})\ge r_j-q_i$. The Lean theorem `det_bound` starts with these
entry inequalities and allows any field with an additive valuation in
$\mathbb R\cup\{+\infty\}$.

The estimate follows directly from the determinant expansion.
`depthShift_perm` uses invariance of a finite sum under a permutation
to show that $\sum_j(r_j-q_{\sigma(j)})$ is independent of $\sigma$.
In `det_bound`, induction on a finite set of columns adds the entry
inequalities to bound the valuation of each permutation product. The
sign is $1$ or $-1$ and does not change its valuation. The valuation
inequality for a finite sum therefore gives
$$
v(\det A)\ \ge\ \sum_j(r_j-q_j).
$$

`sum_le_of_det_one` specializes this to $\det A=1$, giving
$\sum_j r_j\le\sum_j q_j$. This is the volume comparison needed when
recovering an ambient endpoint in `FacetCrossExtensionStatement`.
The estimate also applies to a single weight space whose determinant is
known through a character value.
