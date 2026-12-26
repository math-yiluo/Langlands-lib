# The covered L-group in a pinned matrix realization

`PinnedExtensionStatement` supplies the ordinary L-group and centre
identification used in `CoveredLGroup`. This is a derived realization of
(2.6.1) and the central case of (2.6.3) in T. Kaletha, *Covers of reductive
groups and functoriality*, arXiv 2209.14357v2, pp. 32–33
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The matrix coordinates come from `MW.MatrixChart`.

Let $G$ be quasi-split over a field $F$ of characteristic zero. There exist
geometric pinning data $d$ with maximal torus $T$. For any such data and a
continuous homomorphism $q:W\to\Gamma_F$ from a Hausdorff topological group,
the result gives a chart for the identity twist. Its ordinary L-group is a
closed subgroup of $\mathrm{GL}_n(\mathbb C)\times W$. The dual group enters
by $g\mapsto(g,1)$, the projection is the second coordinate, and the pinned
splitting is $w\mapsto(\sigma(w),w)$.

Write $p:X_*(T)\to\pi_1(G)$ for the canonical map to the algebraic
fundamental group. The analytic character group of $\pi_1(G)$ embeds onto
the full centre of the matrix dual. The image of $z$ is the dual torus
matrix with character $z\circ p$. This formula fixes the identification
used in the twisting law, including its equivariance for conjugation via $q$.

For every normalized central cocycle $t$ in `TwoCocycle ρ`, the resulting
`CoveredLGroup.Law` gives topological exactness, a continuous section with
factor set $t(q(w),q(v))$, and the unique comparison with prescribed cochain
formula for a change of cocycle. The closed matrix subgroup describes the
ordinary extension. The covered extension uses its space with the twisted
multiplication defined in `CoveredLGroup`.
