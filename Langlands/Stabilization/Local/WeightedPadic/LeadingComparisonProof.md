# Changing the restricting parabolic on the leading layer

`TraceImage.Separation.leadingComparison` proves `LeadingComparison` for
two restricting charts with the same Levi embedding and twisting origin.
The inducing chart may have Levi dimension at most that of the common
restricting Levi. For each series and parameter the two normalized Jacquet
traces differ by an element of `Graded.lower`, the span of inductions of
covariant distributions from strictly smaller sources.

The proof applies `leadingReduction` with all three fixed-orbit identities.
`Graded.Cells.expansion` expresses the traces as sums over fixed cells.
The comparison in `LeadingJacquetCellsProof` chooses the same transporter
on both sides of the bijection of leading cells. `Graded.Cells.fullOrbit`
then identifies the two contributions with the same transported trace.
For every remaining fixed cell `Graded.Cells.properOrbit` gives either
zero or one of the inductions generating `Graded.lower`. Cancelling the
common sum leaves a difference in that subspace. The argument compares
the traces on the Levi itself and uses no distributional density hypothesis.
