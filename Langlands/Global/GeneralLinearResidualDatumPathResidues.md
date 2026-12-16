# Residues along a path of singleton shifts

Let $D$ be a labelled chart with $k$ intervals, and let $X$ be a singleton
path with gap and cluster bounds $A,\eta$. Assume that the first $t<k$
intervals are singletons. `HasPathTubeBounds` requires the real tube estimates
at each point between successive levels $X_j,X_{j+1}$ for $j<t$. On the
segment from $0$ to $X_0$ it also requires the aligned pole orders to vanish.

Write $E(x)$ for the grouped entry of the translated block sum on the plane
with real base $x$. Then `groupedEntry_eq_path_residues` gives

$$
 E(X_t)=E(0)+\sum_{j<t}\ \sum_{h>j,\ L_h=L_j} J_{jh}.
$$

The entry `IsPathJump` at $(j,h)$ is a `joinedBlockEntry`, including its
contour and measure factors. Its chart has one fewer interval by
`IsCrossingChart`. Delete $j$, extend the interval at $h$, and take the base
$y$ with the surviving differences from $X_j$. The actual plane of the jump
has the extended interval raised by $1/2$ relative to the others. The bounds
at level $j$ and separation modulo half-integers hold at $y$. `IsPathResidueSum`
records the entire double sum with these witnesses.

The formula follows by applying `singleton_shift_of_tubes` on every segment.
The parameter $q\in[0,r]$ corresponds to fraction $q/r$ of the segment.
`IsJoinBase.admissible` and `IsJoinBase.separated` transfer the bounds.
Summing the successive differences telescopes.
`groupedEntry_eq_path_residues_of_close` takes $E(X_0)=E(0)$ as a
separate hypothesis. For `HasPathTubeBounds` this last equality follows
from `groupedEntry_eq_of_regular_segment`.

For the original singleton chart take $t=b-1$. The level has just one
interval in the tail, so `HasHigherDatumContourExpansion.of_initialPath`
allows it as the starting level. The term $E(0)$ belongs to the interval
Gram span by `blockSum_zero_mem`. For injective source labels the inner
sums are empty. Thus `HasHigherDatumContourExpansion.of_pathResidues`
reduces higher contour expansion to finding the block continuations and
path estimates and, for repeated labels, proving membership of the total
jump in the interval Gram span. This reduction does not require separate
membership of the jumps or move their raised charts back by a half-step.
