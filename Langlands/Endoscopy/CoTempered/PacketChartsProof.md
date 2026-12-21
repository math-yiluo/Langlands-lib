# Towers for prescribed splittings from packet charts

`Langlands.Endoscopy.CoTempered.packetCharts` proves
[`PacketChartsStatement`](PacketCharts.md) by applying `packetChartsOf` to
[`packetStage`](PacketStageProof.md) and [`packetCuts`](PacketCutsProof.md).
The key point is to include **all** models of each chart. This lets us choose
models on both sides of a cut while keeping the prescribed splitting at the
root of the tower.

## Models and cuts

For each parabolic in range, compatibility supplies counts realized by the
packet. Choose a splitting witnessing realization. Under the normalization
hypotheses, the first part of `packetStage` gives an action of the finite
normalizer. Applying the chart's lift to this action and forming the stage
with the chosen counts and splitting gives a member of `Chart.models`.
Thus every class indexed by `AtParabolic` is nonempty.

For fixed source level, target level and block count, let $C$ be the union
of these classes with those indices. Suppose $P$ in $C$ has $t+2$ blocks.
Apply `Factors` to a class witnessing membership. It supplies an inner
class with $t+1$ blocks and a one-block outer class with the same intermediate
level. Choose a model $I$ of the inner class and a model $O$ of the outer
class. Both belong to $C$ at their respective indices. The comparisons in
`Factors` give normalized permutation data for $P$ and `StageMaps P I O`
for this triple. This proves `ClosedUnderCuts`.

## The root and the tests

At the top parabolic $p$, take an action from `packetStage` and use the
**given** counts $N$ and splitting $S$ in its chart. The resulting stage
belongs to $C$ by the given proof of `Realizes`.

For any member of $C$, unpack the chart, action, counts and splitting
witnessing membership. The row hypotheses supply multiplicity-freeness,
normalization and the residual scalar identities. When there is one block,
apply the test hypothesis to those very counts and that splitting. These
facts give `Prepared.stage` for the member. Together with root normalization,
root membership and closure, this proves `AdmitsCuts`. Applying `packetCuts`
gives `HasTower` for $p,N,S$, with normalized merged general linear operators
and the prescribed tests at the one-block stages. The chart comparisons and
the tests remain hypotheses of the reduction.
