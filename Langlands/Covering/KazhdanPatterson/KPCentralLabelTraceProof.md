# From a weak central label to trace class

`kpCentralLabelTrace` proves `KPCentralLabelTraceStatement`. The proof uses
the weak eigenvalue condition on the original family only for those genuine
discrete summands that also have the prescribed group central character.

## A common ideal

For a fixed label, `label_ideal` places the entire closed sum inside the
closed weak eigenspace using `isClosed_quotientCentralEigenspace`. The
nonzero invariant measure is positive on open sets. The theorem
`coverEnvelopingValue_of_quotientCentralEigenspace` turns the weak equations
into pointwise central derivative equations for every smooth pullback of a
representative. Each equation has the same scalar throughout the label.

Suppose one such pullback is nonzero. Its central derivatives span at most
the line through it. By
`isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue`, a cofinite
ideal kills it on all archimedean slices. Evaluating on a smooth slice at
each point, `coverEnvelopingValue_of_slice` gives zero as the corresponding
derivative function. Consequently the common scalar for each element of the
ideal vanishes, so the same ideal works for every other smooth pullback.
If there is no nonzero pullback of this kind, use the unit ideal and the
pointwise equations directly.

## Evaluation and trace

`label_bound` chooses the chamber of `kpChamberIdealBound` and applies its
bound to the common ideal. Each `TraceSmooth` representative is square
integrable by almost-everywhere equality with its label vector. This yields
a continuous square-integrable majorant, up to individual multiplicative
constants, for the selected constant terms on that label.

Take the Lie group model from `kpLabelChamberEvaluation` and repeat this
one majorant as a constant sequence for every degree and joint level. The
resulting bounded evaluation maps meet the hypothesis of `kpLabelManifoldTest`.
That theorem gives both trace-class conclusions and the range, outside
invariance and trace-weight assertions.
