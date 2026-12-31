# Factorization of packet charts with fixed regular operators

`ArthurChartCutsStatement` combines the packet cut of `ChartCuts` with the
two reflection comparisons of `ArthurStage`. It is an internal reduction
for induction in stages in the co-tempered scalar relation.

Fix charts `Y`, a selection `C` of one splitting per nonempty chart and
regular Arthur data `Z` for each parabolic in range. `ChartLines` records
these data independently of the cut. `ChosenModel` insists that the
induction is the selected one and that its regular model comes from
`ArthurLines.models` with the given action, counts, and realizing splitting.
In particular, the regular operator for the same parabolic uses the same
lines whether it appears in the direct or a shorter induction.

Assume the intermediate keys exist, the residual parameters are
co-tempered, packets in range are multiplicity-free, and the selected
models admit normalized permutation comparisons. The remaining assumption,
`ChosenGeometry`, concerns triples whose ordered blocks and residual keys
match. It supplies the product coordinates, topological conditions and
compatibilities of `Presentation.ArthurStage` on the induced regular
models. Then `Factors Y` holds. This conclusion provides the two shorter
charts at each cut and the operator comparisons for **all** their
splittings. The statement leaves the construction of the geometric data
and the permutation comparisons as hypotheses.
