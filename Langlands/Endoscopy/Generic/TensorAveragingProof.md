# Passage to the two independent averages

`tensorAveraging` proves `TensorAveragingStatement`. For a transported
row, change variables in each quotient integral by the measure preserving
map in `RowTransport`. Equivariance and involutivity turn evaluation of
the pulled back test into evaluation at the transported orbit. Reindexing
the terms gives the destination distribution times the stated multiplier.

Decompose a product test as a finite sum of pure tensors. Pullback by a
pair of homeomorphisms pulls back the two factors separately, so the
multipliers in the tensor distribution multiply. For each matching index
the source pullback therefore has the same value as the target pullback,
by matching at the common destination index. Linearity gives matching of
the two means. Apply this argument twice, once for each factor, and invoke
the given transfer on the resulting Lie algebra tests.

For each mean the chart formula holds eventually for the original test,
the pullback and the mean. Inside the chart the common scalar distributes
over the mean and outside the chart all three functions vanish. Compatibility
of the inverse chart with the lifted action near the identity then identifies
the scaled mean with the corresponding mean on the group. For the target
these local compatibilities follow by projection to the two factors.
The twice averaged source test reduces to the once averaged test by
involutivity, leaving the two required averages in the target. The other
clauses of `TransfersTo` are unchanged.
