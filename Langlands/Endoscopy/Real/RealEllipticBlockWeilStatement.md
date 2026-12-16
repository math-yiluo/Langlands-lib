# Weil parameters on the odd sign spaces

[AGIKMS, Appendix E.1, p. 196, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3) uses a parameter factoring through the endoscopic embedding. This module isolates the group calculation suggested by that condition in the elliptic, twisted even orthogonal case. Its coordinates come from `EllipticInvolution.decompose`, which diagonalizes the twisted sign on the space of hyperbolic pairs. All groups of isometries here act on complex vector spaces.

## Two determinant corrections

Write $s=r(\mathrm{none})$. The ordinary pairs are indexed by $I_+$ and $I_-$ according to their signs in $r$. The two odd spaces have a final axis each, along $(1,s)$ and $(1,-s)$ in the weight-zero pair. Put $s_+=s$ and $s_-=-s$. For either block $(I,t)=(I_\pm,s_\pm)$, `Proper I t` preserves the bilinear form with hyperbolic pairs and last coefficient $2t$ and has determinant one.

`block` acts by the usual weight planes and by the character $\ell_t$ on the last axis, trivial on $\mathbb C^\times$ with $\ell_t(j)=t$. In `planes_det` the action is reindexed along a finite enumeration to apply the determinant formula for a product of endomorphisms. The pair action scales reciprocal directions and swaps them on the odd Weil coset. Consequently the determinant character of the block is $\ell_{\delta(I,t)}$, where

$$\delta(I,t)=(-1)^{|I|} t.$$

`preserves` checks the pairing on each plane and the last axis. In odd dimension, scaling the block by its determinant character gives determinant one and still preserves the pairing. This yields the homomorphism `parameter`. `parameter_cancel` proves that applying the same scalar once more recovers the original block. The product of the two signs $\delta$ is $(-1)^{m+1}$ by `product_orientation`. These formulas include empty sets of ordinary pairs.

## Embedding and factorization

`RealEllipticBlockWeilStatement` states existence of an injective homomorphism $\eta$ from the direct product of both proper groups and $W_{\mathbb R}$ to the even orthogonal semidirect product for any sign character $\chi$ with $\chi(j)=(-1)^{m+1}$. It lies over the identity on $W_{\mathbb R}$. In the standard representation in `coords r`, the action of $((g_+,g_-),w)$ on each block is $\ell_{\delta(I_\pm,s_\pm)}(w)g_\pm$. This module states the existence assertion without proving it. The product of the corrections accounts for the determinant required by the target. A sign character of the Weil group is determined by its value on $j$ since every nonzero complex number is a square.

`sourceParameter` pairs the two normalized actions with the identity on the Weil group. `split_parameter` computes the two final axis coefficients under the swap and restricts the other pairs to their index sets. `IsBlockMap.factor` proves that composing this section with any such embedding recovers a parameter in the specified weight basis. The proof cancels the two corrections separately and uses faithfulness of the standard representation over a fixed Weil element. For strictly decreasing positive ordinary weights, `factor_blocks` combines the existence assertion and `RealTorusLiftStatement` with `IsEllipticLift.weights` and `IsEllipticLift.factor` to obtain the equality up to conjugacy by the even dual group for any section satisfying `HasRealTorus`.

These are group identities. Identifying the map with a normalized endoscopic embedding, its analytic and algebraic properties, and the associated stable packet and transfer of test functions require separate arguments.
