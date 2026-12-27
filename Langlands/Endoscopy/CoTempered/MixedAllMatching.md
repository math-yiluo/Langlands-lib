# Local matching for the principal comparisons

`AllMatchingStatement` is an internal reduction for the GL comparisons in
the mixed step of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6(c). It uses
the local gluing method of `SimultaneousTransfer.SingleTransfer` and
`SourcePatching` for the principal matching data of `MixedChartedKeys`.

For a family of Weil parameters and a pair of keys, `AtKeys` assumes the
charts for the family and its swap, the same rational matching datum in
both charts, and the source Levi hypotheses of `MixedAllCharts.Charted`.
It adds `Germs` for that datum. This requires a zero-dimensional parameter
space, a continuous twisted orbit parameter and a continuous stable
parameter. The parameters agree at every regular point in the norm locus
of a matching row. For each stable test and near every parameter value,
there must be one source test solving all the matching equations in that
neighborhood. Under the additional condition `marked`, require the same
local solvability for each source test in the opposite direction.

Then `MixedAllCharts.Charted` holds, and every connected test at the first
key has a matching GL test (`ToGL`). If `marked` holds, every GL test at
the second key also has a matching connected test (`FromGL`). This lets
the whole and shortened hatted comparisons use both directions, while
other comparisons need only the first. The reason is that the prescribed
orbital values have compactly bounded parameter support and clopen
cutoffs act on all terms in a row by the same scalar. Existence of the
local solutions is a hypothesis in each direction used.
