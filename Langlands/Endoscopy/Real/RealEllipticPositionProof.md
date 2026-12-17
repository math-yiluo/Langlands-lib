# Monomial action of the split torus normalizer in type D

`Langlands.Endoscopy.Real.realEllipticPosition` proves
[`RealEllipticPositionStatement`](RealEllipticPositionStatement.md).
This is the linear algebra used in the vector representation for the Bruhat
position argument on that page. The even special orthogonal group in
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
provides the setting. The argument here concerns only the split torus in
complex coordinates.

Write $\bar i$ for `i.swap`, the axis paired with $i$, and $\chi_i(a)$ for
`torus a i`. On each pair indexed by $t$ in `Half m` the two characters
are $a_t$ and $a_t^{-1}$. Let $D(a)$ be the diagonal matrix of these values.

## Finding the permutation

For each $a$, `Normalizes Q` supplies a $b$ with $QD(a)=D(b)Q$. At every
nonzero entry $Q_{ri}$, cancellation gives $\chi_i(a)=\chi_r(b)$. Thus
two nonzero entries in row $r$ force equality of the two column characters
for every $a$. In `weight_ext`, set the coordinate of the first column's
pair to $2$ and all others to $1$. Its two axes have values $2$ and $1/2$,
while every other axis has value $1$. This identifies the column and proves
`row_unique`.

By `EllipticFiltration.Isometry`, opposite columns satisfy

$$
\sum_k Q_{ki}Q_{\bar k,\bar i}=1.
$$

In `monomial_of_normalizes`, a nonzero summand supplies a row $p(i)$ with
$Q_{p(i),i}\ne 0$. Row uniqueness makes $p$ injective, hence a permutation
$\pi$ of the finite set `Index m`. Put $s_i=Q_{\pi(i),i}$, a complex unit.
Row uniqueness also gives $Q_{\pi(i),j}=0$ whenever $i\ne j$. This is
`EllipticFiltration.Monomial π Q`.

## Opposite axes and sign

In `evenSigned_of_monomial`, reindex the pairing sum by $k=\pi(l)$.
Only $l=i$ contributes, so

$$
s_i Q_{\overline{\pi(i)},\bar i}=1.
$$

Write $\overline{\pi(i)}=\pi(j)$. The entry on the left would vanish
unless $j=\bar i$. Hence $\pi(\bar i)=\overline{\pi(i)}$ and
$s_i s_{\bar i}=1$. Splitting the product over the two copies of `Half m`
by `Fintype.prod_sum_type` now gives $\prod_i s_i=1$.

The matrix `Q.submatrix π id` is diagonal with entries $s_i$. Taking its
determinant by `Matrix.det_permute` and `Matrix.det_diagonal` yields

$$
\operatorname{sgn}(\pi)\det Q=\prod_i s_i=1.
$$

Since $\det Q=1$, injectivity of the integer cast into $\mathbb C$ gives
$\operatorname{sgn}(\pi)=1$ in $\mathbb Z^\times$. Together with the
exchange identity this proves `EvenSigned π`. The argument includes
$m=0$, when `Half m` has just the index `none` and its two axes still
have distinct characters.
