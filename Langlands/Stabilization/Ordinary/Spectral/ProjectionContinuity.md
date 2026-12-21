# Continuity of the central projection on the height domain

Arthur, *A stable trace formula I*, §3, (3.6), p. 40, uses test functions
with a fixed central character. In the coefficient comparison of *A stable
trace formula III*, §9, pp. 131–132, it matters which tests are available.
This module derives a topological fact for passing from compactly supported
functions on the norm-one group to such tests. It treats continuity and
support modulo the centre. It does not assert smoothness or the existence
of a particular finite level.

## A parameter integral

Let $H$ be a second countable locally compact Hausdorff group with its
Borel measurable space and $Z$ a closed subgroup. Take a measure $dz$ on
$Z$ finite on compact sets, a continuous unitary character $\chi$ and
$f\in C_c(H,\mathbb C)$. The lemma `continuous_centralLift_project` proves
continuity of
\[
 x\longmapsto \int_Z f(zx)\chi(z)\,dz.
\]
Given a compact neighbourhood $K$ of $x$, for every $y\in K$ the integrand
vanishes off $Z\cap (\operatorname{tsupp} f) K^{-1}$. This is compact
by closedness of $Z$. The continuous parameter integral over this fixed
compact set agrees locally with the given integral.

## Descent by multiplication

Write $A=G(\mathbb A_F)$ and now take $H=G(\mathbb A_F)^1$. The Lean
hypotheses on $G$ are affineness and local finite type over the number
field $F$. Let $Z$ be a central subgroup of $A$. The homomorphism
`centralProduct` sends $(z,h)$ to $zh$ in the height domain
$D=\texttt{CentralFibre.domain}\ Z$. The factorization of points of $D$
makes it surjective. If $Z$ and $D$ are both closed in $A$, the open
mapping theorem for locally compact groups with $\sigma$-compact source
makes this continuous surjection open, hence a quotient map
(`isQuotientMap_centralProduct`).

Take a continuous unitary character $\zeta$ of $Z$ and a right invariant
measure finite on compact sets on the kernel $Z\cap H$, realized as a
subgroup of $H$. Pullback of `CentralFibre.project` along `centralProduct`
gives the product of $\zeta(z)^{-1}$ and the preceding integral at $h$
for the restricted character. The quotient map criterion proves
`continuous_height_project`. Finally `height_project_mem` combines this
continuity with central equivariance (`project_mul`) and `compact_mod`.
The product of the closed central subgroup in $D$ with the compact set of
representatives is closed, so its containment of the nonzero set extends
to the topological support. This proves membership in
`continuousTestSubmodule` for the character on $Z$ viewed inside $D$.
