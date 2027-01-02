# Detecting changes of parabolic by integral gradings

The comparison of adjacent intertwining operators in AGIKMS §§2.1–2.3
uses parabolics with a fixed Levi. `GradedChambers` is a matrix criterion
for distinguishing them by their dual nilradical weights. It requires
that for each parabolic $Q$ some integral split central grading $x$
cut out $Q$ exactly. For any subgroup $H$, the condition $H\leq Q$
must be equivalent to the following entry condition for every $h\in H$.
If the $(i,j)$ entry is nonzero, the grade of $i$ is at least the grade
of $j$.

Assume the [chamber cone description](AdjacentFace.md). If the weights
of $Q$ are a subset of the weights of $R$, take a grading defining $R$.
All the weights of $R$ are nonnegative on it, so the same holds for
$Q$. The cone description then gives the entry condition for $Q$,
proving $Q\leq R$ (`le_of_subset`). Only the weight inequalities in the
cone description are needed here.

For a faithful frame and [signed chambers](SignedChambers.md), if no
weight is lost from $Q$ to $R$, none is lost from $R$ to $Q$ either.
Indeed a loss in the other direction would yield the missing weight
with opposite sign. Thus both inclusions hold. The two parabolics have
the same intersection with every root Levi, which contradicts distance
one. This proves [`DetectedWalls`](DetectedWalls.md).

`PadicHeights.nonempty_of_weight` handles a possible empty index set of
determinants. A nilradical weight is a nonzero restricted coroot, so
[determinant detection](PadicHeights.md) exhibits an index. In particular
an actual detected wall supplies an index without a rank assumption.
