# Levi signs under subdivision of an endoscopic face

`leviSign` proves both parts of [LeviSignStatement](LeviSubdivision.md).
A subdivision of each target face with the prescribed labels and dimensions
implies the coefficient formula `Rows.Signs`. For all finite rows this
formula is equivalent to `Rows.Weighted`, independently of the subdivision
hypothesis.

The coefficient is the one in B. Xu, Appendix A, Proposition A.1, p. 948,
(A.3), counting the Weyl classes from (A.2) on p. 947
(`xu-2017-moeglin-parametrization-pdf`, SHA-256
`ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
The argument below derives it by cutting open convex sets. To apply this
criterion to a group one must supply the cell parametrizations and check
their dimensions as required by `Rows.Geometric`.

## One cut

For a linear subspace $L$ and an open convex set $U$, let $v(L,U)$ be
$(-1)^{\dim L}$ if $L\cap U$ is nonempty and zero otherwise. The lemma
`cut` proves that for a linear form $a$,
$$
 v(L,U\cap\{a<0\})+v(L,U\cap\{a>0\})+v(L\cap\ker a,U)=v(L,U).
$$

Consider $S=a(L\cap U)\subseteq\mathbb R$. If $a|_L=0$, the wall is all
of $L$ and both strict sides are empty. Otherwise $a|_L$ is surjective,
hence open by finite dimensionality. Its image $S$ of the relatively open
slice is open. When $0\in S$, an interval about zero gives points on both
sides. The lemma `wall_rank` identifies the kernel in $L$ with
$L\cap\ker a$ in the ambient space and shows that its dimension is one less
than $r=\dim L$. The three terms then total
$2(-1)^r+(-1)^{r-1}=(-1)^r$. When $0\notin S$, convexity of $S$ rules out
opposite signs. Exactly one side contributes if the slice is nonempty,
and all three terms vanish if it is empty.

## Counting all cells

`transversal` allows an empty slice and a finite set of labels representing
each realized sign pattern exactly once. It proves by induction on the list
of forms that the sum of $(-1)^{\dim\mathrm{cellSpace}}$ over these labels
is $v(L,U)$. With no forms, coverage and uniqueness give one label for a
nonempty slice, and membership rules out labels for an empty slice.

For the first form $a$, `sum_split` filters the labels by its three signs.
On a strict side intersect $U$ with the corresponding open half-space. On
the wall replace $L$ by $L\cap\ker a$. A point in each new slice has an
original representative with the same first sign, hence a representative
in the filtered set. Two such representatives agreeing on the remaining
forms agree on the whole list, so they coincide. These are precisely the
changes of subspace in the recursion for `cellSpace`. Applying the induction
hypothesis three times and then `cut` proves the sum formula.
`Subdivision.sign_sum` specializes it to all labels and uses `nonempty`,
`rank_eq` and `dimension_eq` to obtain the prescribed signs.

## Collecting coefficients and weights

Fix a target $j$. Write $m_{ij}$ for the number of classes $z$ in row $i$
with target $j$, and $r_i$ and $s_j$ for the ambient and endoscopic ranks.
`Rows.coefficient` expresses the sum over `Fibre j` as a filtered sum over
pairs $(i,z)$. Grouping by $i$ gives $\sum_i(-1)^{r_i}m_{ij}$. Applying
`Subdivision.sign_sum` to the subdivision supplied at $j$ makes this
coefficient $(-1)^{s_j}$.

For a weight $b$, grouping the inner sum of each row by target gives
$\sum_j m_{ij}b(j)$. Interchanging the finite sums and substituting the
coefficients yields $\sum_j(-1)^{s_j}b(j)$. Conversely, taking $b$ to be
the indicator of $j$ recovers its coefficient. This proves
`Rows.signs_iff_weighted` for arbitrary complex weights.
