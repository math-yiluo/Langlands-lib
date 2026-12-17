# Orthogonal sum length under finite-index restriction

Let $\pi$ be a unitary Hilbert representation of $G$. Suppose it is an
orthogonal sum of $m$ irreducibles on $G$ and its restriction to a subgroup
$H$ of finite index is an orthogonal sum of $r$ irreducibles. Then
`IsOrthogonalSumOf.card_restrict_le_mul_index` gives
\[
r\le m[G:H].
\]
Both lengths count multiplicities. The subgroup need not be normal.
This bound lets one count terms of a decomposition on the identity
component without separating their conjugacy classes.

## Projection argument

Write $a_s$ for the isometric embeddings of the restricted summands and
$b_t$ for those of the full summands. For a subgroup embedding $a_s$,
`cosetProjectionNormSq` evaluates the quadratic form
\[
F_s(x)=\sum_{q\in G/H}\|a_s^*\pi(g_q^{-1})x\|^2
\]
using the chosen representatives $g_q$ of the left cosets. It is the real
part of the quadratic form of `finiteIndexConjugateSum` applied to
$a_sa_s^*$. This projection commutes with $H$, so the operator sum commutes
with $G$. Its compression by $b_t$ is scalar by the unitary Schur lemma.
Thus $F_s(b_t y)=c_{st}\|y\|^2$ with $c_{st}\ge 0$. The term for the
identity coset gives $\|a_s^*x\|^2\le F_s(x)$ by unitarity on $H$.

For each $t$, summing over $s$ and using Parseval's identity on the
restricted sum gives $\sum_s c_{st}=[G:H]$. For each $s$, take a nonzero
$x$ in the range of $a_s$. Expand $x$ using the full summands. The triangle
inequality and Cauchy–Schwarz give
\[
\|x\|^2=\|a_s^*x\|^2
\le \left(\sum_t\|a_s^*b_tb_t^*x\|\right)^2
\le \left(\sum_t c_{st}\right)\sum_t\|b_t^*x\|^2.
\]
The last sum is $\|x\|^2$ by Parseval's identity on the full sum, so each
row sums to at least one. Summing the row and column bounds proves the
claim. The two coordinate identities used here follow from orthogonality
and surjectivity in `sum_adjoint_coordinates` and
`sum_norm_sq_adjoint_coordinates`.
