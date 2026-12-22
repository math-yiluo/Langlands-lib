# The two central covers on rational points of a quasi-split group

`QuasiSplitStatement` assembles the constructions of T. Kaletha, *Covers
of reductive groups and functoriality*, arXiv 2209.14357v2, Definition
2.1.9 and (2.1.1)–(2.1.2), pp. 10–11, and Constructions 2.3.1 and
2.3.3, pp. 20–22 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The statement works over a locally compact Hausdorff topological ring
which is a field, with the classical inputs specified below. Its intended
case is a local field of characteristic zero with its Weil group.

## Comparison on the actual lattices

Fix a quasi-split group $G$ and a choice of maximal torus $T$ and
simply connected cover as in `GroupScheme.AlgebraicFundamentalGroup`.
`scLatticeMap` is the equivariant map $f:X_*(T_{sc})\to X_*(T)$.
`latticeProjection` identifies its cokernel with the fixed algebraic
fundamental group of $G$ via the comparison of choices. Pulling back
central two-cocycles and adjoining the trivial cochain gives the map whose
Pontryagin dual is `barToPseudo`. The first assertion is surjectivity
of this continuous homomorphism $\bar\pi_1(G)\to\tilde\pi_1(G)$.
It applies to every such choice.

## Inputs for the covers

`IsAdmissiblePresentation` requires $T$ to lie in a rational Borel and
takes as input the topologically exact rational point presentation in
Lemma 2.3.2. Concretely the presenting group $H$ is a locally compact
Hausdorff topological group with a split projection onto $T(F)$ and
kernel identified topologically with $G_{sc}(F)$. There is a central
extension $T_{sc}(F)\to H\to G(F)$. The torus map, the section followed
by projection to $G(F)$, the map from the kernel to $G(F)$ and the
inclusion of $T_{sc}(F)$ into the kernel agree with the maps of rational
points from the choice. The sign convention for the central inclusion is
$u\mapsto (u,d(u)^{-1})$ with $d:T_{sc}(F)\to T(F)$. The points carry
the affine point topology. Existence of this presentation is a premise.

`QuasiSplitAt` takes a continuous map $q:W\to\Gamma$ to the absolute
Galois group, ordinary torus correspondences for $T$ and $T_{sc}$,
functoriality along $d$ (`IsNaturalTorusLLC`), and `BoundedCochainLifting`
for $T$. These are the ordinary torus inputs of Lemma 2.2.1, Construction
2.3.1 and Appendix B, with their precise forms in `Torus` and
`TorusSplitting`.

## Output

Use all hypercocycles of $f$ as indices in `familyExtension`. The
assertion supplies a lift $\sigma$ of $d$ with the evaluation formula of
`IsTorusSplitting`. The extension `P.extension` is the quotient of the
pullback over $T(F)$ by the lift of $T_{sc}(F)$ using $\sigma^{-1}$ in
the covering torus. Its kernel is $\bar\pi_1(G)$. The map from
$G_{sc}(F)$ is induced by the inclusion of the kernel of the split
projection. `HasBothCovers` changes kernel by `barToPseudo` via the
central pushout, with continuous surjective comparison and induced lift.
For each of these two extensions `IsSplitCentralCover` asserts a locally
compact Hausdorff total group, topological exactness, centrality and a
continuous lift of $G_{sc}(F)\to G(F)$. Every continuous character of the
kernel to $\mu_n(\mathbb C)$, $n>0$, gives a topologically exact central
covering map by pushout, with the indicated kernel map and induced lift.
The construction here is relative to the given admissible presentation.
