# Localizing projected KP traces

`IsKPProjectedTrace A P c z` says that $A\pi_P$ is trace class and $z=c\operatorname{tr}(A\pi_P)$, where $\pi_P$ projects orthogonally onto $P$. The full bounded operator $A$ may have a non-trace-class complementary part. Multiplying $A$ and $z$ by a common scalar preserves the relation.

## Cutoff limits

Transport the action by any unitary identification with a finite-measure $L^2$ space furnished with `PeriodCells`. The cell diagonal of the transported $A\pi_P$ agrees almost everywhere with the integrable diagonal supplied by `PeriodCells.trace_diagonal`. Its integral over a measurable cutoff, multiplied by $c$, tends to $z$ as the omitted measure tends to zero. `diagonal_limit` follows by absolute continuity of the integral and invariance of the trace under isometric conjugation.

If the full action in these coordinates is convolution on a discrete subgroup quotient by a continuous compactly supported function, `period_limit` gives the geometric version. On each compact measurable cutoff subtract the integral of the cell diagonal of the transported $A\pi_{P^\perp}$ from the integral of the periodized kernel diagonal. The difference times $c$ tends to $z$ as the omitted measure tends to zero. Apply `kpQuotientConvolution.cutoff` to the splitting of the input into its two orthogonal projections. The two integrals need not have separate limits.

## The two word traces

`kpLinearRestrictedWordTrace.projected` uses the ambient ordinary word after the integrated restricted test, the labelled cuspidal subspace, and `kpLinearNormalization`. Both assertions follow from `KPLinearLabelWord`.

`KPTraceCoverData.traceTest_projected` uses the tame word after `fullTraceTest`, the labelled genuine space, and scalar one. Central labels give smoothing and hence the trace-class property for the selected test. Postcomposition by the word preserves this property. `traceTest_eq_full` places the selection on the input. These identifications supply the projected traces independently of the choice of quotient coordinates or a convolution formula.
