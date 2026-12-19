# Standard parabolic subgroups and long representatives of split Sp and odd SO

This module works with the matrix groups `SplitBC.points b n F` of
`Langlands.Endoscopy.Classical.SplitBC`: $\mathrm{Sp}_{2n}(F)$ (`b = sp`,
$d=2n$) and $\mathrm{SO}_{2n+1}(F)$ (`b = oddSO`, $d=2n+1$), realized by the
antidiagonal Gram matrix $Q$ of AGIKMS A.3. For each standard parabolic subgroup
it gives the coordinate labels of its block shape, the fixed-point description
needed by `SelfDualBlocks.IsFormGroup`, and an explicit representative of
$w_0w_0^M$ in the group. Coordinates are numbered $0,\dots,d-1$ and
$\bar x=d-1-x$.

## Labels of a flag

A set of cuts $c$ (`EvenOrthogonal.Cuts n`) is a finite set
$0<e_1<\dots<e_r\le n$. Its standard parabolic subgroup is the stabilizer of the
isotropic flag $V_{e_1}\subset\dots\subset V_{e_r}$ of initial coordinate
spaces. Its Levi factor is $\mathrm{GL}_{e_1}\times\mathrm{GL}_{e_2-e_1}\times
\dots\times\mathrm{GL}_{e_r-e_{r-1}}\times G_{n-e_r}$. `cutLabel b c x` is the
integer label

$$
\mathrm{lab}(x)=\begin{cases}
\#\{i:e_i\le x\}-r, & x<e_r,\\
r-\#\{i:e_i\le \bar x\}, & \bar x<e_r,\\
0, & \text{otherwise.}
\end{cases}
$$

So the blocks $[e_{i-1},e_i)$ get labels $-r,\dots,-1$, the middle block
$[e_r,d-e_r)$ gets $0$, and the mirror blocks get $1,\dots,r$. The labels are
monotone (`cutLabel_monotone`) and self-dual (`cutLabel_isSelfDual`). The
supporting lemmas `two_mul_le_size` ($2n\le d$) and `last_le` ($e_r\le n$) enter
there. Negative labels occur only at $x<n$ (`lt_of_cutLabel_neg`) and positive
labels only at $x\ge n$ (`le_of_cutLabel_pos`).

## The form

`gramSign b n F x` is the entry of $Q$ at $(x,\bar x)$: $-1$ for $\mathrm{Sp}$
at $x\ge n$ and $1$ otherwise (`gram_eq`, `gramSign_of_lt`, `gramSign_of_le`).
`gramUnit` is $Q$ as an invertible matrix, built as a monomial matrix along the
reversal (`coe_gramUnit`). `detCut` is the subgroup $\det=1$ for
$\mathrm{SO}_{2n+1}$ and all of $\mathrm{GL}_d$ for $\mathrm{Sp}_{2n}$. Then

$$
g\in G\iff Q^{-1}\,{}^tg^{-1}Q=g\ \text{ and }\ g\in\texttt{detCut}
$$

(`mem_points_iff`). The block radicals of any monotone labelling lie in
`detCut`, because unit diagonal block triangular matrices have determinant one
(`unipotentSubgroup_le_detCut`, `oppositeUnipotentSubgroup_le_detCut`). With
`cutLabel_monotone` and `cutLabel_isSelfDual` this gives
`isFormGroup c : IsFormGroup (cutLabel b c) gramUnit (points b n F) detCut`.
`SelfDualBlocks` then provides the Levi decomposition
$P_G=M_G\ltimes N_G$ and the factor closedness used for the open cell. Also,
the unipotent radical of any monotone label shape consists of upper unipotent
matrices (`unipotentSubgroup_le_upperUnipotent`). So $N_G$ lies in the maximal
unipotent subgroup `SplitBC.unipotent b n F`.

## The long representative

Assume $2\ne0$ in $F$. Let $\sigma$ be `longPermOf b c`, the permutation
`SelfDualBlocks.longPerm` of $w_0w_0^M$ for these labels. Write
$\kappa=$ `pinScale b F` ($1$ for $\mathrm{Sp}$, $2$ for $\mathrm{SO}$),
$\varepsilon=$ `pinSign b F` ($1$ for $\mathrm{Sp}$, $-1$ for $\mathrm{SO}$),
$s(y)=$ `blockStart` and $m=\#\{x:\mathrm{lab}(x)<0\}$. The coefficients
`longCoeff b F c y` are

$$
c_y=\begin{cases}
(-1)^{\,n+y-s(y)}\,\kappa, & \mathrm{lab}(y)<0,\\
\varepsilon\,(-1)^{\,n+y+d+s(\bar y)}\,\kappa^{-1}, & \mathrm{lab}(y)>0,\\
(-1)^{m}, & \mathrm{lab}(y)=0,
\end{cases}
$$

and `long b F c` is the monomial matrix $e_y\mapsto c_y\,e_{\sigma(y)}$. The
module proves:

- `long_isReversing`: `long` and its inverse send label $\ell$ to $-\ell$. So
  $\mathrm{long}^{-1}g\,\mathrm{long}\in\bar N$ if and only if $g\in N$.
- `long_mem_ofForm`: ${}^t w\,Q\,w=Q$. This comes from
  `monomial_transpose_mul_mul` and the identity
  $c_y\,c_{\bar y}\,Q_{\sigma(y),\overline{\sigma(y)}}=Q_{y,\bar y}$
  (`longCoeff_form`, using `longCoeff_mul_rev`).
- `det_long`: $\det w=1$. The determinant is
  $\operatorname{sign}(\sigma)\prod_y c_y$. The product over each pair
  $\{y,\sigma(y)\}$ with $\mathrm{lab}(y)<0$ is
  $\varepsilon(-1)^{\text{block size}}$ (`prod_longCoeff_mul`). Each block of
  negative label contributes an even total (`prod_neg_one_pow_blockSize`).
  The middle coefficients and $\operatorname{sign}(\sigma)=(-1)^m$
  (`sign_longPerm`) cancel the rest.
- `long_mem_points`: `long b F c` lies in $\mathrm{Sp}_{2n}(F)$ or
  $\mathrm{SO}_{2n+1}(F)$.

The signs and the powers of $\kappa$ were chosen to match the Tits
representative of $w_0w_0^M$ computed from the pinning of
`Langlands.Endoscopy.Classical.SplitBC` (AGIKMS A.3). A numerical computation
on small ranks checked this match. This module does not state or prove that
identification. Only the three properties above are used.

`latticeScale b F` is the diagonal matrix with entry $\kappa$ at the
coordinates $y>n$ and $1$ elsewhere. Conjugating $\mathrm{GL}_d(\mathcal O)$ by
it gives the stabilizer of the lattice
$\mathcal O^{n}\oplus\mathcal O\oplus(2\mathcal O)^{n}$ for $\mathrm{SO}_{2n+1}$,
and $\mathrm{GL}_{2n}(\mathcal O)$ itself for $\mathrm{Sp}_{2n}$. By its
formula, `long` sends the coordinates $y<n$ (factor $\kappa$) to coordinates
above $n$, and the coordinates above $n$ (factor $\kappa^{-1}$) to coordinates
below $n$. So it maps this lattice onto itself. This module does not prove that
fact.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2
(standard parabolic subgroups, Whittaker datum), §1.8 (the Jacquet integral
with the representative of $w_0w_0^M$), A.3 (matrix realization and pinning of
$\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$). The labels, the closed-form
coefficients and the lattice scaling are internal to the Library.
