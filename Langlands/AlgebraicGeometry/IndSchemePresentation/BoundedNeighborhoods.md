# Bounded open neighborhoods of stages

Let $P$ present $F$ by a sequence of schemes over a field $K$, with closed
immersions between successive stages. Write $S_n$ for `P.stageRange n`,
the image of $X_n(K)$ in $F(K)$. A subset is bounded if it lies in some
$S_m$. `HasBoundedNeighborhoods` means that every $S_n$ lies in a bounded
open subset of $F(K)$ for the final Zariski topology.

For a family of natural automorphisms $\tau_i$ of $F$, `IsStageCover`
means that the translates $\tau_i(S_d)$ of a single stage cover $F(K)$
and for each $n$ the set of indices of translates meeting $S_n$ is finite.

`BoundedNeighborhoodsStatement` assumes that $K$ is algebraically closed
and the stages of $P$ have finite type. It asserts that each $S_n$ is
closed and that a natural transformation to another presented functor
carries $S_n$ into some stage of the target. Finally, a cover as above
implies `HasBoundedNeighborhoods`.

This criterion isolates the topological step in passing from a bounded
set of representatives for lattice orbits to local finiteness, as in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.2 and 3.4.
The formulation uses only the stage maps and the final topology. The
idea is to remove all translates disjoint from a given stage. Each stage
tests this removal against only finitely many closed sets, and the
remaining open is contained in finitely many translates.
