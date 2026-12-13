# Simultaneous local branches at all roots of a regular matrix

Let $G=\mathrm{GL}_r(F)$ over a characteristic-zero nonarchimedean local field, $P(g)=g^n$ with $n$ nonzero in $F$, and $y\in G$ regular semisimple. Equip $G$ with its Borel measurable structure and a bi-invariant Haar measure $\mu$. Give each root $t$ of $P(t)=y$ an arbitrary neighborhood $W_t$.

`KPRegularPowerBranchesStatement` asserts that the root set is finite. There is an open neighborhood $V$ of $y$ for which $P^{-1}(V)$ is the disjoint union of open neighborhoods $D_t\subset W_t$ of the roots. Each $P:D_t\to V$ is bijective and satisfies
$$
 P_*(\mu|_{D_t})=\left|\det\left(\sum_{i=0}^{n-1}\mathrm{Ad}(t)^i\right)\right|_F^{-1}\,\mu|_V
$$
with the residue-normalized absolute value. This supplies simultaneous changes of variables for a sum over roots, allowing local data at each root to dictate the initial neighborhoods.

## Proof

`kpRegularPowerBranches` first uses openness of the regular locus in characteristic zero to choose a compact neighborhood of $y$ in that locus. Its preimage is compact by `kpRegularPowerCompactness`. At each root `kpRegularPowerChange` gives an initial open branch with its measure formula. In particular the compact fibre is discrete, hence finite.

To shrink a branch freely, the proof shows that the image of every neighborhood of a root is a neighborhood of $y$. The matrix power derivative at $t$ sends $Zt^{-(n-1)}$ to $\sum_{i=0}^{n-1}\mathrm{Ad}(t)^i Z$, by reversing the finite sum in the derivative formula. This is surjective by `isUnit_det_kpPowerLinearTerm`. The strict derivative theorem for neighborhood filters and the open embedding of the units give the claimed neighborhood property.

Separate the finite set of roots by pairwise disjoint open sets. Intersect each with its initial branch and the interior of $W_t$. The images of these smaller sets have a common neighborhood of $y$. The part of the compact preimage outside all smaller sets is compact and its image misses $y$, so the common neighborhood can also avoid that image. Choose $V$ open there inside the original compact neighborhood. On each initial branch the inverse image of $V$ lies in its smaller set by injectivity. Restricting the initial measure formula to $V$ gives the result, including the case of an empty fibre.
