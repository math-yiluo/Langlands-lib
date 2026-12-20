# Block form of a tensor product of block-diagonal L-parameters: proof

`Langlands.Endoscopy.Parameter.tensorBlocks` proves `TensorBlocksStatement` (module `Langlands.Endoscopy.Parameter.TensorBlocks`). Suppose that $g_1\,\phi(t)=B_1(t)\,g_1$, where $B_1(t)$ is the block-diagonal sum of the blocks $\tau_{1,i}\,|\cdot|_E^{c_{1,i}/2}$ of Deligne length one reindexed by $e_1$. Suppose also that $g_2\,\chi(t)=B_2(t)\,g_2$, where $B_2(t)$ is the sum of the blocks $\tau_{2,j}\,|\cdot|_E^{c_{2,j}/2}\boxtimes S_{d_{2,j}}$ reindexed by $e_2$. Then, for every enumeration $\sigma$ of the pairs $(i,j)$, the proof conjugates `tensorL φ χ` by

$$g=g_1\otimes g_2=\texttt{tensorGL}\,(g_1,g_2)$$

to the block-diagonal sum of the blocks $(\tau_{1,i}\otimes\tau_{2,j})\,|\cdot|_E^{(c_{1,i}+c_{2,j})/2}\boxtimes S_{d_{2,j}}$, reindexed by the explicit equivalence `TensorBlocks.blockEquiv σ e₁ e₂`. This is the distributivity of the tensor product over direct sums together with $S_1\otimes S_d=S_d$, as used blockwise in Appendix A.1 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`). The Lean proof is a direct matrix computation.

## The conjugating matrix

The value of `tensorL φ χ` at $t$ is `tensorMatrix (φ t) (χ t)`, the Kronecker product indexed by `Fin (N₁ * N₂)` through `finProdFinEquiv`. The value of `tensorGL (g₁, g₂)` is `tensorMatrix g₁ g₂`. Since `tensorMatrix` is multiplicative (`tensorMatrix_mul`), the two hypotheses give

$$(g_1\otimes g_2)(\phi(t)\otimes\chi(t))=(g_1\phi(t))\otimes(g_2\chi(t))=(B_1(t)g_1)\otimes(B_2(t)g_2)=(B_1(t)\otimes B_2(t))(g_1\otimes g_2).$$

It remains to identify `tensorMatrix B₁(t) B₂(t)` with the reindexed block-diagonal matrix of the statement.

## The reindexing

The block $k$ of the target has coordinates $(u,w)$ with $u$ in `Fin (h₁ i * h₂ j)` and $w$ in `Fin (d₂ j)`, where $(i,j)=\sigma(k)$. `TensorBlocks.blockEquiv σ e₁ e₂` composes the following equivalences:

1. split $u$ into $(u_1,u_2)$ by `finProdFinEquiv.symm`;
2. replace the block index $k$ by the pair $\sigma(k)$ (`Equiv.sigmaCongrLeft`);
3. send the coordinate $((u_1,u_2),w)$ of the pair $(i,j)$ to the coordinate $(u_1,0)$ of the block $i$ and the coordinate $(u_2,w)$ of the block $j$ (`TensorBlocks.pairEquiv`; the Deligne coordinate of the first factor ranges over `Fin 1`);
4. apply $e_1\times e_2$ and then `finProdFinEquiv`.

`TensorBlocks.blockEquiv_apply` records its value on $(k,(u,w))$, which holds by `rfl`.

## The entries

Every index of `Fin (N₁ * N₂)` is the image under `blockEquiv` of some $(k,(u,w))$. At two such images, the entry of the reindexed target matrix is its entry at $(k,(u,w))$ and $(k',(u',w'))$. The entry of `tensorMatrix B₁(t) B₂(t)` is, by `TensorBlocks.tensorMatrix_apply` and `blockEquiv_apply`, the product of the entry of `blockFamily F E τ₁ c₁ (fun _ => 1) t` at the two coordinates of the first factor and the entry of `blockFamily F E τ₂ c₂ d₂ t` at the two coordinates of the second factor.

- If $k\neq k'$, the target entry is zero (`TensorBlocks.blockFamily_apply_ne`). Since $\sigma$ is injective, $\sigma(k)\neq\sigma(k')$, so either the first components or the second components differ, and the corresponding factor of the product is zero.
- If $k=k'$ with $\sigma(k)=(i,j)$, all three entries are entries of single blocks (`TensorBlocks.blockFamily_apply_eq`, unfolding `blockEntry`). The Deligne entry of the first factor is `GlobalGL.arthurEntry 1` at two coordinates of `Fin 1`, which equals $1$ (`TensorBlocks.arthurEntry_one`: both exponents in the definition of `arthurEntry` vanish). The Weil entry of `tensorL (τ₁ i) (τ₂ j)` at $(t_1,1)$ is the product of the Weil entries of $\tau_{1,i}$ and $\tau_{2,j}$ at the coordinates $u_1,u_1'$ and $u_2,u_2'$ (`TensorBlocks.tensorL_apply`, by `rfl`). The square root $|t_1|_E^{1/2}$ of the Artin norm (`(artinNorm F E).half`) is positive, hence nonzero in $\mathbb C$, so `zpow_add₀` gives $|t_1|_E^{c_{1,i}/2}\,|t_1|_E^{c_{2,j}/2}=|t_1|_E^{(c_{1,i}+c_{2,j})/2}$. The two sides then agree by `ring`.

## Axioms

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
