# Independence of the tower in the adelic condition

Fix the embeddings at all places. The adelic condition of T. Kaletha,
*Global rigid inner forms* (2018), §3.5, uses an inverse limit of
complexes of tori. For the resolution in `Resolution`, each index has
its own tori and each comparison of indices gives transition maps. This
allows the following cofinality argument on cochains.

Let $S$ and $R$ be exhaustive towers. For a compatible family of
$T$-points on $S$, choose a stage dominating an arbitrary index $i$
and project to $i$. Two possible stages are comparable, so compatibility
and transitivity give the same answer. If $i\leq j$, projecting first to
$j$ and then to $i$ gives this answer as well. The argument for $U$ is
identical.

`AdelicComplex.Cocycle.reindex` applies these projections to the two
coordinates at the stages of $R$. The finite stages have the discrete
topology, so composing with a projection preserves continuity. The maps
are equivariant and commute with the isogenies, which gives the cocycle
identities and transports the two change-of-representative equations.
Thus `Change.reindex` gives a single compatible cochain witnessing the
new equality. These constructions give `reindex` on the degree-two
quotients.

Reindexing through an intermediate tower agrees with direct reindexing
by the same projection argument, and reindexing to the original tower
acts as the identity. This proves the equivalence `towerEquiv`.
Projection commutes with embedding the band in the first torus. It
therefore preserves the image of every adelic band cocycle, in
particular both the image of a global class and the image assembled
from a fixed family of local extensions.

Consequently `BandH2.AdelicCondition.changeTower` keeps the same local
extensions. Since the finite condition quantifies over all admissible
indices, `BandH2.isCanonical_iff` gives equivalence of the two canonical
class predicates. Exhaustiveness suffices here. No arithmetic
admissibility of the towers is required for this comparison.
