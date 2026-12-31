# The twist equation for the torus factor of an intermediary lift

`WeylDiagramStatement` gives the twist equation of KS (4.4.2) on the ambient dual torus for every intermediary lift in a [dual chart with Weyl actions](WeylComparison.md). For a matching diagram in which the inclusion of the connected centralizer intertwines the lattice actions, these Weyl actions also give [ChartAction](DiagramFixed.md).

Work over a nonarchimedean local field of characteristic zero. Write $s$ for the chart coordinate, $\widehat\theta$ for pullback by the pinned torus automorphism, and $w(s)$ for the contragredient action on the dual torus. At each Weil element $w$ there is a unique torus point $c$ representing the central cocycle $a'(w)$ of the endoscopic datum and satisfying the following identity. For every intermediary lift $(d,w)$ and every factorization $g d g^{-1}=j_G(v)b$ with $b$ commuting with the matrix twist,
$$\frac{v}{\widehat\theta(v)}=\frac{s}{w(s)}\,c^{-1}.$$
Here $v$ measures the aligned endoscopic lift relative to the twist-commuting representative. [WeylComparisonStatement](WeylComparison.md) supplies such lifts and factorizations. This is the torus equation before taking the quotient involving the auxiliary group.

For the action assertion the diagram map $j:I_{\bar F}\to T$ is required to satisfy $\rho_G(\sigma)j_*y=j_*\sigma y$ for all cocharacters of the connected centralizer. The lift over $w^{-1}$ then acts on evaluation at $j_*y$ by precomposition with the action of $w$ on $y$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–46, the comparison of actions, the calculation of (4.4.2) and the fixed torus in Lemma 4.4.C.
