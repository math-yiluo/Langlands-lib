# First residues on the ordered chamber

For labels $L$ let $P$ be the product of $s_i-s_k-1$ over $i<k$ with
$L_i=L_k$. `IsDominantWall L j h z` says that $z$ is strictly decreasing
and that $(j,h)$ is the unique pair in this product with $z_j-z_h=1$.
`dominantCofactor` is the product $Q$ after deleting this pair, and
`dominantResidue` is the function $G/Q$ for a supplied numerator $G$.

The geometric assertion `dominantWall_of_crossingChart` concerns the
original singleton chart and an ordered path. Every point $s$ of the
shorter crossing chart has the same real part $z$ on such a wall and
satisfies $s_j-s_h=1$. In fact the crossing time lies in the open moving
segment and the real parts there are strictly ordered. By
`IsSingletonSegment.pole_iff` any pair with real gap one and matching
labels has first index $j$ and crosses at the selected time. Separation of
the stationary centres makes the crossing times injective, fixing the
second index too. For the complex equality the proof evaluates
`singletonLineFactor_eq_mul_sub` at its root. The isometry in
`IsCrossingChart` transports both identities to the shorter chart.

On a wall the product of $|z_i-z_k-1|$ over the remaining pairs is a
strictly positive lower bound for $|Q(s)|$ whenever $\Re s=z$.
At a point with $s_j-s_h=1$, suppose $G$ is continuous there and
$G=P g$ locally off the zeros of $P$. In the transverse perturbation
$s+w\,\mathrm{blockDirection}$ the omitted factor becomes $w(j-h)$
with indices viewed as complex numbers. Hence for small nonzero $w$ the
full product is nonzero. Cancelling gives $G/Q$ along the punctured line,
and continuity gives `IsDominantWall.tendsto_residue`. The argument is a
direct evaluation of the limit defining `HeightIntervalChart.transverseResidue`.
