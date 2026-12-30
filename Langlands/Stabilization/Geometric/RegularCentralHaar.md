# Regular centralizer volumes invariant under the full centre

In the global Levi formulas of Arthur, *A stable trace formula III. Proof
of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), one has to compare
orbital coordinates on different lifts. This construction supplies a family
of local measures for which central translation of a lift preserves the
centralizer volume. The centre here is the full centre of each group of
local points. No freeness hypothesis on its action on conjugacy classes
is needed.

Take a compact neighborhood $K$ of one separately at each place and in
each component. Let $U$ be the union of conjugates of its interior. For a
strongly regular point $x$, the part of $U$ inside $H_x$ is relatively
compact. Indeed the rational points of the representing centralizer torus
map onto $H_x$. Their images in a closed faithful matrix representation
commute and are geometrically semisimple. Each element in the intersection
is conjugate to a member of $K$, so `ToralCompactBound.compact_classes`
puts them all in a compact set. The field hypothesis for this estimate
holds at infinity by finite dimensionality over the reals and at finite
places by local compactness for the completion norm.

The centralizer is commutative. `exists_unitMass` and uniqueness therefore
show that `unitImage U x` gives $U$ mass one and is a Haar image for every
strongly regular $x$. The definition `HaarFamily.withUnitVolumes` keeps
all ambient measures fixed and uses these images. The transport law follows
from conjugation covariance and central invariance of `unitImage`, including
at points where that definition gives zero. Choosing the compact neighborhoods
by local compactness proves `exists_central`. Existence of ambient bi-invariant
Haar measures then gives `nonempty_central`.

For any complete family with central invariance, `normalization_iff`
characterizes when it supports regular lifts for a given distribution
basis at prescribed common central offsets. The required conditions are
ordinary orbital realization of every label in a regular sum, equality
of the stably null space with the regular stable kernel, and `MatchesBasis`.
The last condition compares a measured sum on one system of representatives
per class with the kernel of the corresponding basis sum. Necessity follows
from the normalization properties. Sufficiency uses `normalization_of_translates`
with the local measures furnished by completeness. In particular, full
central invariance alone does not establish stable matching between distinct
rational orbits.
