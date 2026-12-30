# The finite integral box in covering coordinates

For restricted product cover data $D$ over a number field, let $\pi$ denote the adelic projection. Select a finite list of distinct finite places containing all non-tame finite places. In `kpTestBlock` take local models $G_p$ with continuous group isomorphisms $e_p$ to the selected covers, the block of all infinite places and the remaining lifted levels as tail. Write $U_p$ for the preimage in $G_p$ of the linear integral subgroup under local projection after $e_p$. The function `kpBlockInfinite` projects the infinite block and joins the resulting local matrices into an infinite adelic matrix.

Suppose the block map is measurable and the restriction of a measure $\eta$ to its range is the image of the product of $\sigma$-finite measures $\mu_p$ on the selected models, a $\sigma$-finite measure $\gamma$ on the infinite block and a probability measure on the tail. For every archimedean window $W$ such that the preimage under $\pi$ of the linear box $B(W)$ is measurable, `KPTraceCoverBoxStatement` gives
$$
\eta(\pi^{-1}B(W))=\left(\prod_p\mu_p(U_p)\right)\gamma(\mathrm{kpBlockInfinite}^{-1}(W)).
$$
Here $B(W)$ is `kpTraceLinearBox W`, with integrality imposed at every finite place.

## Proof

The range criterion for `kpBlockCover` only tests the coordinates outside the two distinguished blocks. At every such place tameness identifies the linear level with the integral subgroup. Thus the full inverse image lies in the range. In block coordinates the selected conditions are membership in $U_p$, the infinite condition is the preimage of $W$ under `kpBlockInfinite`, and all tail coordinates are allowed. The coordinate description follows by evaluating the covering projection place by place. Restricting $\eta$ to the range and using the product measure formula proves the equality, with tail mass one.
