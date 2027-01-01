# The adjusted projection on geometric points

`PinnedProjection` compares a pinning on the simply connected derived cover over
$K$ with a pinning and Kostant root maps for the group over $E$, given an
$F$-isomorphism $\varphi:E\simeq K$. It records a map of root systems and
rational points over $\varphi^{-1}$, a point of the source torus adjusting
that map to match the chosen simple root points, and an element $m$ of the
cover over $K$. After transporting the output to $K$, the adjusted map is
$y\mapsto\pi(mym^{-1})$ on geometric points, where $\pi$ is the given cover
projection.

`PinnedProjection.nonempty` proves existence for algebraically closed fields
$E,K$ of characteristic zero. The argument combines the following constructions.

1. Extend the pinning of the cover and its rational points along
   $\varphi^{-1}$ using `RootPointMap.exists_scalar`.
2. Apply `RootPointMap.exists_projection` to the base change of the cover to
   $E$. Transport its conjugating point back to $K$. Naturality of the
   projection and cancellation of the inverse coefficient maps identify the
   composite on geometric points.
3. Use `RootPointMap.exists_adjustment` on the composite and multiply the
   conjugating point on the right by the image of the adjusting torus point.

`correction` passes to the point convention of the splitting correction.
`correction_points` gives the same projection formula by identifying the
constant point on the identity algebra with the rational point under
`basePoints`. These are geometric comparisons. Galois equivariance of the
root indexing and centrality of the descent defect are separate conditions
in `LocalLieFamily.CoverAlignment`.
