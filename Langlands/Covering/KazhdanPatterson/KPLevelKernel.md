# Smooth archimedean tests at finite level

Let $\sigma$ be a continuous unitary action of the infinite general linear group, commuting with a finite-place action $\pi$. Write $L_g$ for the integrated action of a smooth compact kernel and $P_U$ for the orthogonal projection onto the vectors fixed by $\pi(U)$.

`kpIntegratedKernel_intertwine` passes a bounded intertwiner through the vectorwise integral. In particular $L_g$ commutes with finite translations. The fixed space is $\sigma$-invariant, so $P_U$ commutes with $\sigma$ by unitarity, hence also with $L_g$. The restricted action `kpLevelAction` is continuous and unitary.

Assume that every smooth compact kernel acts by a Hilbert–Schmidt operator on the fixed space for a subgroup $V$. The convolution reduction in `ArchimedeanUnitaryTraceClassReduction` gives trace class on that space. Intertwining with the inclusion and applying the ideal property gives trace class of $L_g P_V$ on the ambient space.

For a bounded finite test $B$, two sufficient conditions for trace class of $B L_g P_U$ follow.

* If $B P_U P_V=B P_U$, commuting the projections with $L_g$ gives $B P_U L_g P_V$.
* If $B$ commutes with $\sigma$ and the image of $B P_U$ is fixed by $V$, moving $B$ past $L_g$ gives $L_g P_V B P_U$.

Both arguments use the ideal property. The second applies to left-invariant finite tests without needing right invariance of the Haar measures. The Hilbert–Schmidt estimate is a hypothesis in both versions.
