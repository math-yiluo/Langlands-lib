# The open-cell unit in Levi coordinates

Fix a comparison of an inner family on $B$ with an ambient family on $G$, with coarse parabolic $Q$ and chart $b:B\simeq M$. Let $P=MU$ be another parabolic with the same Levi. Given a natural map $\eta:\mathrm{id}\to r_P i_Q$ on representations of $M$, `cellUnit` transports it along $b$. The counit isomorphism of `SmoothRep.pullbackEquivalence` cancels the two inverse pullbacks by the identity on vectors, so `cellUnit_apply` evaluates to $\eta$ on the same vector. Composing with the signed terminal comparison gives `cellMap`.

Assume the image of $\eta$ contains every Jacquet class represented by a section supported in $QU$. Then `cellMap_range` shows that the terminal contribution of a section $F$ from a face summand, taken modulo $U$, lies in the image of `cellMap` whenever $n\operatorname{supp}(F)\subseteq QU$. Here the support condition is imposed at each point of nonzero evaluation, and $n$ is the chosen conjugating element. Indeed $QU$ is stable under left multiplication by $M$, and `cellUnit_apply` gives the transported image condition for `jacquetMap_range`.

This combines the open-cell description for opposite induction with the normalized terms of AGIKMS, Appendix B.1–B.2. The range conclusion is an inclusion for the indicated sections.
