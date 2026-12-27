# Induction counts in the presentation model

A packet presentation $p$ and a listed Levi $L$ have the same target and residual group. The presentation uses the finite external tensor of its general linear factors. The Levi uses a smooth representation $S$ of $\mathrm{GL}_n(E)$.

`StarPairColumn.Models` asks for conjugation by one element of the target group carrying the presentation parabolic to the Levi's parabolic. Under this conjugation the two normalizing half characters must agree, the residual projections must agree and a linear equivalence must intertwine the GL actions pulled back to the presentation parabolic (`Along`). These conditions are uniform in the residual packet member. They do not involve a decomposition of either induction.

`StarPresentationCountsStatement` says that under these conditions, if the Levi occurs in the data and $A$ satisfies `InducedColumns` for $S$, then $A$ satisfies `StarPairColumn.Multiplicities` for $p$. Thus for each residual occurrence the column counts every target irreducible in the actual induction of the presentation and vanishes in every other group.

This is a model comparison used when combining the packet decomposition with the induction calculations of AGIKMS §7.5, pp. 131–132 and Appendix C, Theorem C.1.1 and Remark C.1.2, pp. 166–167. Its hypotheses on coordinates specify how the two realizations of normalized induction are related.
