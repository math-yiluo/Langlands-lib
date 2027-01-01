# Reading the ordered average on a simple copy

Fix a smooth representation and an atom of its restriction at $x,s$.
`pureAlong_survives` equates the [two fixed-space tests](Criterion.md) on
its class with survival of the ordered average on some vector of the atom,
for a model containing $x$ and factors realizing the indicated groups.

By [`Factors.pure_test`](../Selection.lean#L20), survival amounts to
containment in the pure space. By `pureAlong_iff` the two fixed spaces are
nonzero exactly when the class comes by parahoric induction from a simple
Levi label. The bridge is [`Blocks.atom_iff`](../Blocks.lean#L76). For a
given label its induced class is simple, so a copy lies in the corresponding
block, which [`AtPoint.pure`](../AtPoint.lean#L40) puts inside the pure
space. Conversely [`AtPoint.identify`](../FlatLabel.lean#L18) finds the
label of a block containing an atom of the pure space.

`System.ordered_test` lowers the offered plane of an incident old cell
while keeping its two radicals. `PlaneFacts.closed` puts $x$ on this plane.
For the very same cell, [centrality and the restriction test](ReadSystem.md)
identify the old selection with the evaluated old operator fixing every
vector of the atom. Combining the equivalences yields the two tests used
in [`ProjectorComparison.uniqueEvaluation`](../ProjectorComparison.lean#L128).
