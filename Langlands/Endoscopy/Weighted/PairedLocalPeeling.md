# Paired comparison on a block of places

This implements the finite comparison in Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, §17.3, p. 179, Definition 17.15,
Remark 17.16 and Lemma 17.17. The coefficient comparison is Lemma 17.18
on pp. 180–181 (`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).

Let \(I\) be a paired Levi interval above \(M=(M_1,M_2)\). Write \(c_L\)
for `pairedScalar M (I.pair L)`, the quotient of the two relative indices
at \(L\) and \(M\). Given ordinary values \(J_W,K_W\) indexed by sets
of places \(W\) and root subsystems on the respective sides, evaluate
the two stable recursions at the roots of the paired Levis. Call these
values \(S_{1,W}(L)\) and \(S_{2,W}(L)\). Then `PairedInterval.Matches`
means

\[
  S_{1,W}(L)=c_L S_{2,W}(L) \qquad\text{for all } L\in I .
\]

Suppose the interval is finite, both cuts have adapted bases, a linear
isometry carries the first flats onto the second ones, and each nonzero
ordinary splitting coefficient on the first side gives complementary
lattices in the sense of `CenterPresentation.Complements`. Assume ordinary
splitting on the admitted nodes on both sides for a disjoint partition
\(W=U\sqcup V\) into two nonempty sets. The centre computations in
`PairedInterval` then supply stable splitting with coefficients \(e_i\)
and

\[
  e_1(L,A,B)c_Ac_B=c_L e_2(L,A,B).
\]

* `matches_union` combines comparisons on \(U,V\). Expand both sides
  by stable splitting and apply the coefficient identity to each summand.
* `matches_keep` recovers comparison on \(U\) from comparison on \(W,V\)
  and \(S_{1,V}(M)\ne 0\). Antitonicity of the centres gives triangular
  splitting on both sides. The induction in `peeling` cancels the common
  bottom factor after accounting for all terms with \(A<L\).
* `local_of_peeling` evaluates this conclusion at the top. The resulting
  scalar is `ρ.coefficient M`. On either side `Cuts.stable_top` identifies
  the ambient node with `RootInduction.full` by equality of their root sets.
  `StableTower.stable_below` then restricts the recursion to the reachable
  nodes, where the ordinary values on \(U\) are assumed to agree with the
  prescribed local rows.

The hypotheses on the ordinary values, including identification of the
retained rows, are explicit. Applying the result to orbital integrals
requires the splitting formulae, the two block comparisons, nonvanishing
and localization with the chosen measures.
