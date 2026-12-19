# The long Weyl permutation of a self-dual labelling

Let $\mathrm{lab}:\{0,\dots,N-1\}\to\mathbb Z$ be a monotone labelling of the
coordinates of $F^N$. Its level sets are the consecutive blocks of a block
shape (`SelfDualBlocks.shape`). The labelling is *self-dual*
(`IsSelfDual lab`) when $\mathrm{lab}(N-1-x)=-\mathrm{lab}(x)$ for all $x$. So
the reversal $x\mapsto \bar x = N-1-x$ exchanges the blocks of label $\ell$ and
$-\ell$. This is the block pattern of a standard parabolic subgroup of a
classical group whose Gram matrix is antidiagonal: the Levi factor is
$\mathrm{GL}_{n_1}\times\dots\times\mathrm{GL}_{n_r}\times G_0$, with the
blocks of negative label, the block of label $0$ and their mirror images.

## Blocks

For a coordinate $y$, `blockStart lab y` is the number of coordinates of
smaller label and `blockEnd lab y` the number of coordinates of label at most
$\mathrm{lab}(y)$. For monotone labels these are the first coordinate of the
block of $y$ and one past its last coordinate (`lt_blockStart_iff`,
`lt_blockEnd_iff`). Self-duality gives
$\mathrm{blockStart}(\bar y)=N-\mathrm{blockEnd}(y)$ (`blockStart_rev`) and the
mirror identity `blockEnd_rev`.

`blockReverse lab hlab` reverses each block,
$y\mapsto \mathrm{blockStart}(y)+\mathrm{blockEnd}(y)-1-y$. It keeps labels
(`lab_blockReverse`), is an involution (`blockReverse_blockReverse`) and
commutes with the reversal (`blockReverse_rev`).

## The long permutation

`longPerm lab hlab hdual` is the involution $\sigma(y)=\overline{\tau(y)}$, where
$\tau$ is `blockReverse`. It is the coordinate permutation of
$w_0w_0^M$, the longest element of the Weyl group times the longest element of the
Levi's Weyl group. The module proves:

- $\mathrm{lab}(\sigma y)=-\mathrm{lab}(y)$ (`lab_longPerm`), so $\sigma$ carries
  the block of label $\ell$ onto the block of label $-\ell$;
- $\sigma(\bar y)=\overline{\sigma(y)}$ (`longPerm_rev`) and $\sigma^2=1$
  (`longPerm_longPerm`, `longPerm_sq`);
- $\sigma(y)=y$ if and only if $\mathrm{lab}(y)=0$ (`longPerm_eq_self_iff`);
- $\operatorname{sign}\sigma=(-1)^{\#\{x:\mathrm{lab}(x)<0\}}$
  (`sign_longPerm`). The fixed points of $\sigma$ are the coordinates of label $0$.
  The other coordinates form $\#\{\mathrm{lab}<0\}$ transpositions, because
  `card_neg_eq_card_pos` gives $\#\{\mathrm{lab}<0\}=\#\{\mathrm{lab}>0\}$ and
  `card_neg_add_card_zero_add_card_pos` counts all coordinates.

## Monomial matrices

For a permutation $\sigma$ and units $c_y$ of a commutative ring $R$,
`monomial σ c` is the invertible matrix sending $e_y$ to $c_y e_{\sigma(y)}$.
Its entries and those of its inverse are given by `monomial_apply` and
`monomial_inv_apply`. As a matrix it is
$P_{\sigma^{-1}}\cdot\mathrm{diag}(c)$ (`coe_monomial`), so
$\det=\operatorname{sign}(\sigma)\prod_y c_y$ (`det_monomial`).

- `monomial_isReversing`: if $\mathrm{lab}(\sigma y)=-\mathrm{lab}(y)$ for all
  $y$, then `monomial σ c` and its inverse are antidiagonal for the block shape
  (`IsReversing`). So conjugation by it exchanges the upper and the lower block
  unipotent subgroups.
- `monomial_transpose_mul_mul`: let $J$ have entry $s_x$ at $(x,\bar x)$ and $0$
  elsewhere. If $\sigma$ commutes with the reversal and
  $c_y\,c_{\bar y}\,s_{\sigma(y)}=s_y$ for all $y$, then
  ${}^t m\,J\,m=J$ for $m=$ `monomial σ c`.

The two counting lemmas `mem_iff_lt_card_of_downward` and `eq_of_forall_lt_iff`
identify downward closed sets of coordinates with initial segments.

## Source

The description of $w_0w_0^M$ as the block-reversed reversal is the standard one
for classical groups in their antidiagonal realization. Compare the choice of
$w$ in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.8 and Appendix D. The formulation through integer labels is internal to the
Library.
