# Isotropic columns and the diagram permutation

`Langlands.Endoscopy.Real.realEllipticVector` proves
[`RealEllipticVectorStatement`](RealEllipticVectorStatement.md). It supplies the
matrix argument in `EllipticVector.fixed_diagonalizer` for the pinned outer
action on the even special orthogonal group of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, p. 195](https://arxiv.org/abs/2410.13504v3).

Write $v_i=Q_{ij}$ for the chosen column. Two permutations play different
roles. The pairing uses $\bar i$ (`i.swap`), which exchanges the two axes
of **each** plane. The diagram permutation $P$ (`EllipticKernel.flip m`)
exchanges only the two axes indexed by `none` in the final plane.

Suppose $v_{P(i)}=v_i z$ with $z\ne 1$. At any fixed row of $P$, a nonzero
$v_i$ would give $z=1$ by cancellation. Thus all entries indexed by `some k`
vanish. Write $a,b$ for the entries at `inl none` and `inr none`, respectively.

Since $\bar j\ne j$, `EllipticFiltration.Isometry` at $(j,j)$ gives

$$
0=\sum_i v_i v_{\bar i}=ab+ba=2ab.
$$

Here `Fintype.sum_sum_type` splits the sum by sign and `Fintype.sum_option`
separates each final entry from the vanishing terms. Over $\mathbb C$ either
$a=0$ or $b=0$. The two equations $b=az$ and $a=bz$ then force both to
vanish. This makes the whole column zero, contradicting the pairing at
$(j,\bar j)$,

$$
\sum_i v_i Q_{\bar i,\bar j}=1.
$$

Hence $z=1$. The same proof covers $m=0$, when the sums over `Fin m` are empty.
