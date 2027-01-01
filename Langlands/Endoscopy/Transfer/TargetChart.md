# Chart geometry for auxiliary slices

`Langlands.Endoscopy.Transfer.Descent.TargetChartStatement` gives a
sufficient condition for `TargetSlice.IsChart` in
[the extension of auxiliary tests](SliceTube.md). Work over a
nonarchimedean local field of characteristic zero. Fix a semisimple
slice in the downstairs group of $Y$, with connected centralizer
parametrized by the downstairs group of $V$.

There exists a neighborhood $U$ of the identity in $V.H(F)$ such that
the following holds for every system of auxiliary coordinates $B$ over
this slice. Suppose that for every $x$ in the chosen clopen domain
$B.W$, some point of its lower rational orbit projects into $U$.
The point witnessing this condition may lie outside $B.W$.
Then both chart properties hold.

* The map from $Y.H(F)\times B.W$ to $Y.J(F)$ given by the upper action
  on the lifted point is open.
* Every sufficiently small element of $Y.H(F)$ carrying one lifted
  point of $B.W$ to another belongs to the image of $B.j$. The
  neighborhood of such conjugators works for all pairs of points.

This is a consequence of [local openness downstairs](OpenSlice.md),
[control of conjugators in the full centralizer](FixedSlice.md) and
the auxiliary central extension. The chart criterion concerns existing
auxiliary coordinates. Constructing the coordinates and comparing
stable classes and measures are separate issues.
