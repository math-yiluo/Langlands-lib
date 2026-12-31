# Bounding the residual split rank by the rank of the invariant directions

`geometricSplitRank` proves `GeometricSplitRankStatement` by applying
`geometricSplitRank_of_residual` to `geometricResidualSplitRank`.
Under the one-chart hypotheses, let \(L\) descend a standard geometric
grading and write \(H\) for the identity component of `L.C`. The two
inequalities in the proof are
\[
  \operatorname{rk}_k H
  \leq \operatorname{rk}_F(C.G)
  \leq \operatorname{rank}_{\mathbb Z}(\texttt{t.invariantDirections}),
\]
where the first two ranks are split ranks.

The first inequality is `geometricResidualSplitRank`. It compares \(H\)
with the special fibre of a smooth integral model of `C.G` and uses the
bound on the split rank of that fibre by the generic split rank.

The second inequality is `Chart.splitRank_le_finrank_invariantDirections`.
Here the maximal split torus hypothesis supplies a maximal \(F\)-split
torus \(S\) of `C.G` whose points over a separable closure lie in the
chart torus. Pairing cocharacters of \(S\) with the restricted chart
characters gives an injective map into the integral directions. Since
the chart realizes \(t\), each such direction is invariant under the
transport of weights. Thus the rank of the cocharacter lattice of \(S\),
which equals the split rank of `C.G`, is bounded by the rank of
`t.invariantDirections`. The reduction combines the inequalities by
transitivity.
