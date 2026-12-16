# Clearing the difference-one factors on the ordered chamber

For source labels $L$ let
$$
 P(s)=\prod_{i<j,\ L_i=L_j}(s_i-s_j-1).
$$
The pairs in this product are `dominantPairs L`. `HasDominantBounds` asks
for a common open set containing the closed chamber
$\Re s_1\ge\cdots\ge\Re s_b$. On this set each coefficient $g_i$ must
have a holomorphic clearing $G_i$ agreeing with $P g_i$ wherever $P\ne 0$.
On the chamber with real parts bounded by any given constant, all $G_i$
must satisfy a common polynomial bound in $1+\|s\|$. The open neighbourhood
can have varying width. The estimates are assumptions on the coefficients.

`HasDominantBounds.cancel` passes to a smaller product on any subset of
the chamber with bounded real parts where every omitted factor has norm at
least $\delta>0$. Divide the holomorphic clearings by the omitted product,
restrict the open set to its nonzero locus, and multiply the bound by
$\delta^{-m}$ for $m$ omitted factors.

Two applications give the analytic inputs for deforming singleton planes.

* `HasDominantBounds.tube` treats a strictly decreasing real base. On a
  narrow tube the real parts remain strictly ordered and bounded.
  `singleton_mem_alignedPairs` identifies the aligned pairs of difference
  one, and `exists_realTube_gap` bounds the remaining factors away from
  zero. No pairs of difference zero occur, so `HasRealTubeBounds.of_cleared`
  applies without an additional sign hypothesis.
* `HasDominantBounds.close` treats the entire segment to the origin from a
  weakly decreasing base where every ordered difference for matching labels
  is at most $1/2$. Every factor then has norm at least $1/2$, by its real
  part. Cancelling them all gives holomorphy of the original coefficients
  on a neighbourhood and polynomial growth on the segment of planes.
  `exists_segmentCentre` parametrizes a nontrivial segment by a unit
  direction. `HasRegularBlockStrip.of_holomorphic` and `entry_eq` give
  equality of the two grouped entries for each smooth compactly supported
  profile. At the origin itself the identity is immediate.
