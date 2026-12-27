# Proper induction and the remaining stable row

The calculation is motivated by Arthur, *A stable trace formula I*,
§5, pp. 77–79, (5.8), §7, pp. 98–99, (7.7)–(7.10), and §10,
pp. 144–146, Proposition 10.7. It isolates a conditional algebraic
step when all the inducing systems have been placed over the same
relative twist spaces.

## Recovery of a stable coefficient

For a transfer matrix $D$, `Inverse` supplies, for each stable label
$\psi$, a finitely supported column $v_\psi$ with
$$
 \sum_\pi D(\phi,\pi)v_\psi(\pi)=\delta_{\phi,\psi}.
$$
If $b(\phi)D(\phi,\pi)$ is summable over $\phi$ for each $\pi$,
`recover` evaluates $b(\psi)$ by applying this column to
$\sum_\phi b(\phi)D(\phi,\pi)$. The proof commutes a finite sum
with the absolutely convergent column sums. Only this direction of
inversion is used.

## Weighted columns

Fix `OrbitRows` with finite datum set, weights $q_j$, matrices $D_j$
and stable coefficients $b_j$. `Induction` supplies a common target
constituent system, discrete terms $d_j$ and weights $w_j$ on the
stable proper branches. Write $B_j$ for the stable proper transpose
and $P$ for the representation proper transpose from
`ConstituentTransfer`. Both include the Weyl ratio of the inducing
Levi. The datum weight $q_j$ is separate.

Let $D_j^t$ denote the column transform and $D_{j,M}^t$ the transform
on the discrete labels at each proper Levi, keeping the twist fixed.
`Compatible` assumes summability of the discrete columns, transfer
compatibility with induction at every target and absolute summability
of the proper arrays including copies. `assembly` proves
$$
 \sum_j q_j D_j^t(d_j+B_jw_j)
 = \sum_j q_j D_j^t d_j + P\left(\sum_j q_jD_{j,M}^t w_j\right).
$$
The proof first applies the pointwise transfer calculation to each
row. Summability of the proper terms follows by summing the absolute
arrays over the stable index. The finite datum sum can therefore
pass through the sum over all constituent copies.

`comparison` substitutes $b_j=d_j+B_jw_j$ throughout. For
`principal_iff`, assume this identity only for $j\ne p$. Assume also
$q_p\ne0$, summability of the columns of $b_p$ and an `Inverse` for
$D_p$. Then the formula with $b_j$ on the left is equivalent to
$b_p=d_p+B_pw_p$. Removing the common terms, cancelling $q_p$ and
applying `recover` proves the implication to the remaining stable
row. In the other direction `comparison` applies.

The distinguished index is an input. Identifying it with a principal
datum, constructing the inverse and identifying the transported Levi
weights with the outside sums are separate mathematical requirements.
