# Transport of twisted values along isomorphisms of the blocks

This module proves the transport of the twisted normalized operator of
[`TwistedGL.IsTwistedValue`](../TwistedGL/MainDiagramStatement.md) along isomorphisms of
the inducing blocks. It works over the $p$-adic field $E$, with the pinned twist
$\theta$ of $\mathrm{GL}_N(E)$ given by an involution $\sigma$ of $E$ over $F$, as in
[`MixedPairTwisted`](MixedPairTwisted.md).

Fix a block shape $D$ and a permutation $w$ of its blocks with
$\operatorname{rev}(w^{-1} i) = i$ for all $i$; that is, $w$ undoes the reversal of the
blocks. For the two-block shape $(a,b)$ this is the transposition of the two blocks.

## Results

- `permutedShape_reverse_eq`: the reversed shape permuted by $w$ is $D$ again.
- `thetaBlocks_permuted_heq`: the pinned pullbacks
  `TwistedGL.thetaBlocks` of blocks $\pi$, indexed by the reversed shape and permuted by
  $w$, are the blocks $\pi_i\circ\theta$ of `twistedBlocks` (as a heterogeneous
  equality, since the shapes agree only propositionally). Both families have the block
  $\pi_i$ pulled back by the pinned twist of rank $D_i$ at index $i$. The proof compares
  them index by index with `blocks_heq_of_cast`.
- `isTwistedValue_transport`: let $\varphi_i:\pi_{1,i}\cong\pi_{2,i}$ be isomorphisms of
  the blocks. Let $e_1$, $e_2$ be block equivalences $\pi_{k,i}\circ\theta\cong\pi_{k,i}$
  with $\varphi_i\circ e_{1,i} = e_{2,i}\circ\varphi_i$. Let
  $\Phi = I(\varphi, s): I(\pi_1,s)\cong I(\pi_2,s)$ be the induced isomorphism
  (`TwistedGL.inducedBlockEquiv`). If $U$ is a twisted value for $(\pi_1, e_1)$ at $s$,
  then $\Phi\,U\,\Phi^{-1}$ is a twisted value for $(\pi_2, e_2)$ at $s$.

## Proof of the transport

A twisted value is $U = I(e_1)\circ R\circ\theta^*$. Here $\theta^*$ is a pinned pullback
isomorphism `TwistedGL.PinnedPullback` onto the induction of the pinned pullbacks, and
$R$ is the value of the normalized operator for $w$ followed by the cast of
`TwistedGL.IsNormalizedTo`. For $\pi_2$ the proof takes a pinned pullback $P_2$
supplied by `TwistedGL.pinnedPullback`, and the following ingredients.

1. The pinned pullbacks of $\varphi_i^{-1}$ form isomorphisms
   $e_\theta$ between the pinned-pullback blocks. `TwistedGL.isNormalizedValue_conj`
   conjugates the normalized value for $\pi_1$ by $e_\theta$ into a normalized value for
   $\pi_2$.
2. `hpin`: on every section, $I(e_\theta)\circ P_2 = P_1\circ I(\varphi^{-1})$. Both sides
   are evaluated at every group element with `induced_ext`, using `PinnedPullback.eval`
   and `PiTensorProduct.map_reindex`.
3. `hab` and `TwistedGL.inducedCast_inducedBlockMap`: the cast along the equality of
   shapes intertwines the induced maps of $e_\theta^{-1}$ with the induced maps
   $g_i = \varphi_i\circ\theta$ of the twisted blocks. The index condition on $w$ makes
   the two families agree index by index.
4. `hmid`: by the compatibility $\varphi\circ e_1 = e_2\circ\varphi$ and
   `inducedBlockMap_comp`, $I(\varphi)\circ I(e_1) = I(e_2)\circ I(g)$.

Chaining these identities gives
$\Phi\,U\,\Phi^{-1} = I(e_2)\circ R_2\circ P_2$ on every section, with $R_2$ the
conjugated normalized value composed with the cast.
