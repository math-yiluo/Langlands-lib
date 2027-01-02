# Determination on sections with compact restriction to the open cell

Let $B,P$ be minimal parabolic pairs with generic cell data $(c,\chi)$ as in `GenericCell`. Take an irreducible unitary representation $\delta$ of the zero Levi of $P$ and any complex exponent $x$. If a continuous Whittaker functional on the smooth normalized induction of $(\delta,x)$ vanishes on every section $F$ for which
\[
 n\longmapsto F(n^{-1}c.\mathrm{long}),\qquad n\in c.\mathrm{domain},
\]
has compact support, then the functional is zero. Continuity refers to `smoothInductionTopology`.

This isolates the injectivity assertion of `MinimalWhittakerBruhat`. Vanishing on sections whose restriction is identically zero is already implied by the hypothesis here, since the empty set is compact. The distinction from determination by restriction alone matters because a smooth section on the full flag space can have noncompact support in the open cell coordinates.
