# The rational Aubert relation on the packet models

Let $L$ be a packet group whose distinguished subgroup equals the whole group, and let $D$ be a rational realization of its underlying topological group over a nonarchimedean local field. `packetModels` forms the connected models using the chart and point isomorphism of $D$ with the packet measure of $L$.

The internal comparison `isAubertDual_model_iff` identifies the relation `D.IsAubertDual` on the two chosen representatives of labels $\pi,\sigma$ with the equality $\pi^\sharp=\sigma$ in those models. In particular, `isAubertDual_model` supplies the relation for the chosen dual. This connects the rational formulation of Aubert duality to the representation labels used in the character identities of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §5.4, pp. 102–103.

Indeed, `classMap_model` expresses the pullback of each finite-length class as the class of the literal pullback of the chosen representative. The cuspidal series in `D.InSeries` and `PointSeries` agree by definition. The result follows from `atGroup_dual_iff`, using finite length of irreducibles for the converse. Both formulas use the unadjusted alternating operator and the sign $(-1)^{|I|}$ at a supporting standard Levi $M_I$.
