# Product charts for the Jacquet cells of an adjacent pair

This module constructs the two charts required by `sliceDescent_of_charts`
(module `Langlands.Endoscopy.GenericIntertwining.BlockSliceChart`) for an
adjacent pair of blocks, in both orders of the pair. A chart
(`JacquetChart`) writes the Jacquet cell of the full shape as a product of
the Jacquet cell of the pair and an outer space, measure-preservingly and
compatibly with representatives, characters and half modulus. This is the
change of variables behind computing a Jacquet integral in stages, used in
the reduction to a merged pair of adjacent blocks in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§2.1–2.3 (Lemma 2.2.1). The
statements are derived from the Library's conventions for block shapes,
Tits lifts and Jacquet cells.

## Inversion roots of a permutation supported on a window

Let $\kappa:\operatorname{Fin} d\hookrightarrow\operatorname{Fin} N$ be
strictly increasing and let $\sigma$ be a permutation of
$\operatorname{Fin} d$. Write $\widetilde\sigma$ for its extension by the
identity off the range of $\kappa$ (`Equiv.Perm.viaFintypeEmbedding`).

- `via_inv_image` and `via_inv_of_notMem` compute $\widetilde\sigma^{-1}$
  on and off the range of $\kappa$.
- `window_isInversionRoot_iff`: $(\kappa a,\kappa b)$ is an inversion root
  of $\widetilde\sigma$ exactly when $(a,b)$ is one of $\sigma$.
- `WindowConvex κ` says that the range of $\kappa$ is an interval. Under
  this hypothesis `window_isInversionRoot_mem` shows that both coordinates
  of an inversion root of $\widetilde\sigma$ lie in the range, so
  `windowRootEquiv σ hκ hconv` is a bijection
  `InversionRoot σ ≃ InversionRoot σ̃`, $(a,b)\mapsto(\kappa a,\kappa b)$
  (`windowRootEquiv_val`).
- `window_val`: let $I:\mathrm{GL}_d\to\mathrm{GL}_N$ be a homomorphism
  that puts a matrix in the square indexed by $\kappa$ and has identity
  entries elsewhere (hypotheses `hin` and `hout`). Then $I$ maps the
  element of $U\cap\sigma U^-\sigma^{-1}$ with coordinates $X$ to the
  element of $U\cap\widetilde\sigma U^-\widetilde\sigma^{-1}$ with
  coordinates $X$ transported along `windowRootEquiv`.

## The product chart

Take block shapes $B_0$ of rank $N$, $Q_0$ of rank $d$ and $D$ of rank
$N$, and write $p_C$ for `C.reversePermutation.symm`, the long
permutation of a shape $C$. Assume

$$
p_{B_0}=p_D\,\widetilde{p_{Q_0}},\qquad
\ell(p_D\,\widetilde{p_{Q_0}})=\ell(p_D)+\ell(\widetilde{p_{Q_0}})
$$

(hypotheses `hperm` and `hlen`, with $\ell$ the inversion count
`permutationInversionCount`). Let $P$ be the permutation matrix of $p_D$
and $p=p_D\widetilde{p_{Q_0}}$. For this length-additive product,
`inversionProduct` is the map $(a_2,a_1)\mapsto P a_2 P^{-1} a_1$ from
$(U\cap\widetilde{p_{Q_0}}U^-\widetilde{p_{Q_0}}^{-1})\times(U\cap p_DU^-p_D^{-1})$
to $U\cap pU^-p^{-1}$, and `inversionProduct_measurePreserving` shows that
in inversion coordinates it carries the product of the coordinate measures
to the coordinate measure.

`windowChart B₀ Q₀ D hκ hconv hperm hlen μ` sends a point $x$ of the
Jacquet cell of $Q_0$ and a point $y$ of the Jacquet cell of $D$ to the
point of the Jacquet cell of $B_0$ whose inversion coordinates are given
by `inversionProduct` applied to the coordinates of $x$, moved into the
window by `windowRootEquiv`, and the coordinates of $y$. It uses
`reverseCoordinates` and `reversePoint` of
`Langlands.Endoscopy.GenericIntertwining.BlockCellCoordinates`.

- `windowChart_val`: with $I$ as above, the chart has matrix
  $P\,I(x)\,P^{-1}\,y$.
- `measurePreserving_windowChart`: the chart is measure preserving from
  the product of the two cell measures to the cell measure of $B_0$, by
  `measurePreserving_reverseCoordinates`, the measure-preserving
  reindexing along `windowRootEquiv` and
  `inversionProduct_measurePreserving`.
- `continuous_windowChart_left`: each fibre $x\mapsto e(x,y)$ is
  continuous.
- `windowChart_jacquetChart`: assume in addition, writing $L_C$ for
  `long F C`, that $L_{B_0}=L_D\,I(L_{Q_0})$ (`hlong`), that conjugation
  of $I(h)$ by $L_D$ equals conjugation by $P$ (`hconj`), that the
  entrywise character of $L_D I(x)L_D^{-1}$ equals the entrywise character
  of $x$ for upper unipotent $x$ (`hchar`), and that $\delta$ is trivial
  on $L_{Q_0}^{-1}x$ for $x$ in the inner cell (`hδ`). Then `windowChart`
  is a `JacquetChart` with outer measure the cell measure of $D$, outer
  representative $g(y)=L_D^{-1}y$ and weight
  $\chi(y)=\psi_N(y)^{-1}$. The fibres are closed embeddings: an explicit
  continuous left inverse reads the coordinates of $x$ from the window
  entries of $P^{-1}e(x,y)\,y^{-1}P$, so
  `Function.LeftInverse.isClosedEmbedding` applies. The representative
  identity follows from `windowChart_val`, `hconj` and `hlong`, and the
  character identity from multiplicativity of the entrywise character
  and `hchar`.

## The charts of an adjacent pair

Let $B$ be a block shape with consecutive labels $i,j$ (`hij`), let
$Q=(B_i,B_j)$, let $D$ be the shape obtained by merging the pair
(`B.adjacentMerge`), let $\kappa$ be the embedding of the merged slot
(`adjacentMergedEmbedding`) and let $I_2$ be `adjacentPairEmbedding`.
Write $B'$ and $Q'$ for the shapes with the two blocks exchanged and
$\delta_2$ for `adjacentPairHalfModulus`.

- `determinantNorm_eq_one_of_mem_upperUnipotent`: an upper unipotent
  matrix has determinant of norm one.
- `pairWindow_convex`: the merged slot is an interval, since it is a block
  of $D$ (`pairWindow_range` and monotonicity of block indices).
- `pairHalfModulus_eq_one_of_determinantNorm`: $\delta_2(g)=1$ whenever
  $\lvert\det g\rvert=1$. Indeed $\delta_2$ is the Levi half modulus of $D$
  at the Levi element with $g$ in the merged slot and the identity
  elsewhere, every block of which has determinant of norm one, so it lies
  in `normOneLevi`, which is contained in the kernel of the Levi modulus
  (`normOneLevi_le_ker_leviModulus`).
- `pairHalfModulus_long_inv_mul`: hence $\delta_2(L_C^{-1}x)=1$ for every
  shape $C$ of rank $B_i+B_j$ and every upper unipotent $x$, because the
  Tits lift $L_C$ lies in the integral subgroup and so has determinant of
  norm one.
- `pairJacquetChart` and `pairJacquetChart_swap` apply
  `windowChart_jacquetChart` to $(B,Q)$ and to $(B',Q')$ with the same
  outer cell, that of $D$, the same embedding $I_2$, half modulus
  $\delta_2$, representative and weight. The hypotheses are supplied by
  `Langlands.Endoscopy.GenericIntertwining.BlockPairWindow`:
  `pairWindow_perm`, `pairWindow_perm_swap`, `pairWindow_length`,
  `pairWindow_length_swap`, `pairWindow_entry`,
  `pairWindow_entry_outside`, `pairWindow_long`, `pairWindow_long_swap`,
  `pairWindow_conj` and `pairWindow_character`.

These are the two charts with common outer data that
`sliceDescent_of_charts` requires.
