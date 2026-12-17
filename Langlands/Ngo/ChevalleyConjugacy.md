# Conjugacy and values of Weyl invariants

For Chevalley restriction one needs to compare the values of a Weyl invariant on toral vectors that are conjugate under the full group. `Langlands.Ngo.Chevalley.conjugacy` proves this over any test algebra $A$.

First let $A$ be local, and suppose $g$ carries $\xi$ to $\zeta$ under the adjoint action. The result `cell_intertwining` from `ChevalleyCell` gives a normalizer representative $n$ such that $n^{-1}g$ can intertwine torus points only when they coincide. The comparison of the Weyl image with the Weyl group of the pinned root datum associates a Weyl element $w$ to $n$. By `normalizer_action`, conjugating $\zeta$ by $n^{-1}$ yields a toral vector whose evaluation map is obtained by precomposing the original one with the action of $w$ on functions.

Over the dual numbers of $A$, the adjoint equation says that $n^{-1}g$ intertwines $\xi$ with that new toral vector. Hence they coincide, and the Weyl invariant has the same value at $\xi$ and $\zeta$. This uses the group intertwining property on the dual-number test scheme, without a regularity hypothesis on either vector.

For arbitrary $A$, change scalars to each maximal localization. Naturality transports the adjoint equation and the two evaluation maps. Since equality in $A$ is detected at all these localizations, the result follows.
