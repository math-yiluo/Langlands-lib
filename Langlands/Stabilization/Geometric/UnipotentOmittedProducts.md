# Proper Levi classes when one place is removed

This is a step in the change of summation in Arthur, *A stable trace
formula I. General expansions*, §10, pp. 139–140. It uses the proper
classes of §7, (7.3)–(7.4), and the single-place form of the weighted
comparison in §8, pp. 104–107. It separates a question about global
classes from the comparison of the local integrals.

## The range on global classes

Let \(V\subseteq S\) and fix a proper elliptic class at \(S\). For
**any** relevant elliptic representative \(d\) of its underlying global
class, `ProperClass.mem_range_enlarge_iff` identifies membership in the
image from \(V\) with being unramified outside \(V\). For necessity,
choose a representative of the class at \(V\) by quotient induction
and transport the inertia condition along an equivalence. For sufficiency,
use \(d\) to form the smaller class. If the Levi is quasi-split, its
principal exclusion is inherited because the global class is unchanged.
Injectivity of the map to all elliptic classes proves the required
equality at \(S\).

For \(S=V\cup\{q\}\), with \(q\) finite and outside \(V\), the only
new condition is unramifiedness at \(q\). `mem_range_single_iff`
uses the representative's existing unramifiedness outside \(S\) at
every other place.

## Omitted positions and their integrals

`ProperRepresentatives` keeps a realized representative for every
proper class at \(S\). Its list agrees definitionally with that of
`RealizedTransfers` when the representatives come from such a system.
`StableLevel.LeviLists` identifies the lists at all the enlarged Levis,
including the full group. The embedding `old` preserves the Levi and
enlarges the proper class there. It includes the residual position
precisely for quasi-split Levis. For an actual source the residual case
already carries its quasi-split proof. Hence `LeviLists.omitted` recovers
a proper class ramified at \(q\) from any source outside this embedding.

`LeviLists.range_productIndex` identifies the range of the product
embedding with the range of `old`. It uses an action on the smaller
position space, marked points surjecting onto the orbit quotient, and
isomorphisms with the Weyl groups of the enlarged translates. Enlargement
must commute with translation of each marked point. One inclusion follows
by lifting the translating element across the group isomorphism. For the
other, equality in the orbit quotient supplies a translating element
before enlargement.

`OrbitPositions.offProduct` uses this range equality to put an omitted
source outside `old`. If the original image is absent, the original factor represents
zero directly. Otherwise the theorem uses an arithmetic row comparison
for the ramified proper source, with the same global class in the same
setting. Invariance of ramification allows the measured row to use a
different representative. `ArithmeticComparison.omitted` applies the raw
families, membership and conjugacy-measure inputs to give the
`RamifiedIntegral` witness. Its vanishing still uses the single-place
comparison in `RamifiedIntegral.eq_zero`.

The original orbit representatives, compatibility with translation and
the measured row comparisons are hypotheses.
The argument makes no assertion about transfer of a unit at every place
outside \(V\).
