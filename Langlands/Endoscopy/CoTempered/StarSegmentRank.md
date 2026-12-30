# Induction at the cuspidal rank

`StarSegmentRankStatement` relates two sets of geometric inputs to the derivative calculation in AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. It uses the singleton case of `StarSegmentRows.Positions` with `TableJacquetData.Tower` and `SegAttached`.

Fix a label $\rho$ of rank $m$. The singleton positions give an extension of every residual group by a linear factor of rank $m$. They include finite length of induction from every irreducible linear model on this extension. The extension is determined by the family and degree of the residual group, so the finite length assertion applies at every specified parabolic of rank $m$. Consequently `FiniteInduction` holds for every index $d$ of the twist associated with $\rho$.

The same argument gives the topological conditions in `SupportGeometry`. Admissibility of the Jacquet modules and the orbit comparisons `SupportPositions` at this rank are additional hypotheses for this second conclusion.
