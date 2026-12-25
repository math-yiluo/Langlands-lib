# Extracting interval data from the four Levi predicates

`evenLeviChart` proves `EvenLeviChartStatement`, the p-adic specialization used for the scalar comparison in AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean case is separate.

## Auxiliary results

The module proves five public lemmas in the namespace `EvenBlocks` about the chart cuts of a standard flag `s` of `points m d`:

- `chart_widen`: without a wing, and unless the last cut is `m` and `d` is a square, `Even.chartCuts s` is the widening `s.cuts.widen`;
- `chart_wing`: for a flag `⟨c, some w⟩` with a wing, `Even.chartCuts` is `c.finish`;
- `axis_none`: without a wing, `wingAxis s ρ i` is the coordinate `axis i`;
- `old_start`: an endpoint `k` of `c` has the same start in `c.finish` as in `c`;
- `new_start`: the new endpoint `m + 1` of `c.finish` starts at `c.last`.

The private lemma `finish_intervals` combines the last two: when `c.last = m`, a property of the coordinates and widths of the intervals of `c` that also holds for the final axis with width one holds for every interval of `c.finish`.

## The proof

For a block flag the wing is absent, so `wingAxis` is the original axis (`axis_none`). Unless `d` is a square and the last cut is `m`, so that the final plane is split and is the only residual axis, `Even.chartCuts` widens the original cuts (`chart_widen`); the widening keeps the endpoints, hence the starts and widths of the intervals. The proof takes the two parameter representatives and their duality from each interval, then the discriminant character and the realization of the residual packet from weight zero. The numerical rank equation `c.last + (m - c.last) = m` follows from the bound `c.last ≤ m` on the last cut. The special orthogonal block predicate excludes the exceptional case. A full orthogonal block outside the exceptional case is treated in the same way, its hypothesis identifying the weight zero space with the residual parameter. The full orthogonal predicates are stated with `Even.fullLevel`, which changes only the `extended` field of `Even.level`; the restriction of weights reads only the Galois action and the positive roots of the Levi datum, so the weight spaces are those of `EvenBlocks.ChartData`.

For the exceptional full orthogonal block the chart finishes the cuts. Filtering the endpoints strictly below an old endpoint removes the new endpoint, so every old start and width is preserved (`old_start`). Filtering below the new endpoint leaves all old endpoints, so the new interval starts at the previous last cut (`new_start`) and has width one. Its sole slot is the final axis. The two characters of the split plane provide exactly that pair of weight spaces, and the hypothesis gives degree zero at weight zero; the last endpoint of the finished cuts is `m + 1`.

With a wing both predicates already use the finished cuts and the oriented coordinates (`chart_wing`). In each case the proof extracts the two representatives and their contragredient relation, and uses the last endpoint and the zero-weight degree for the empty residual case.
