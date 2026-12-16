# Diagonal tori of split symplectic and odd special orthogonal groups

`Langlands.Endoscopy.SplitBC.torusStatement` proves
[`TorusStatement`](SplitBCStatement.md) over every characteristic-zero field
$F$ and in every rank $n$. In the [given basis](SplitBC.md) the diagonal
subgroup consists exactly of the matrices

$$
\begin{aligned}
\mathrm{Sp}_{2n} &\quad \operatorname{diag}(t_0,\ldots,t_{n-1},t_{n-1}^{-1},\ldots,t_0^{-1}),\\
\mathrm{SO}_{2n+1} &\quad \operatorname{diag}(t_0,\ldots,t_{n-1},1,t_{n-1}^{-1},\ldots,t_0^{-1})
\end{aligned}
$$

for unique $t\in(F^\times)^n$. The proof is a direct computation with
`gram`, `points`, `weight` and `diagonal`.

## The equations on the diagonal

Write $Q$ for `gram`, $N$ for `size b n` and $\bar i=N-1-i$ for `Fin.rev`.
For $D=\operatorname{diag}(d)$ the $(i,j)$ entry of $D^t Q D$ is
$d_i Q_{ij} d_j$. The only nonzero entry of row $i$ of $Q$ is
$Q_{i,\bar i}=\pm1$. Thus `diagonal_isometry_iff` reduces preservation of
$Q$ to $d_i d_{\bar i}=1$ for every $i$, with the same equation for both
signs. In `diagonal_points_iff` the determinant kernel for odd SO adds
$\prod_i d_i=1$.

In odd dimension, `prod_eq_middle` removes the factor $d_n$ from the
product. Index reversal fixes $n$ and has no fixed point on its complement.
There `Finset.prod_involution` cancels the factors in pairs, leaving
$\det D=d_n$. This explains why the special orthogonal condition determines
$d_n=1$ even though preservation of the form alone gives $d_n^2=1$.

## Recovering the parameters

For the prescribed `weight` the paired values are inverse units, and the
odd middle value is one. Hence `diagonal_mem` places every parameter in the
group. The first $n$ entries recover $t$ by `weight_first`, proving
injectivity.

Membership in `torus` means that the underlying general linear matrix
is in the range of `diagonal`, so all off-diagonal entries vanish.
Conversely, `Matrix.IsDiag.diagonal_diag` reconstructs such a matrix from
its diagonal. For each $i<n$, `exists_weights` builds the unit $t_i$ with
value $d_i$ and inverse $d_{\bar i}$ using the paired equations. Reversal
is an involution, so the reflected weights return the prescribed entries
as well. The only possible remaining position is the odd middle, already
settled by the determinant. This proves equality with `diagonal b t`.
At rank zero the list of pairs is empty, and the odd product argument
still fixes the sole entry to one.
