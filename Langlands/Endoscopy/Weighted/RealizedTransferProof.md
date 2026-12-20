# Simultaneous evaluation of the supplied families

`realizedTransfer` proves `RealizedTransferStatement`. The construction takes
the graph maps from `pairedMatching` and applies `localRealization` separately
to the two diagrams. In each field `regularLieNormalization` gives matching
measures for the two reduction values. This constructs the evaluations and
identifies the ordinary families at every node before using the numerical
comparison hypotheses.

Under those hypotheses `localPairedTransfer` gives the ordinary comparisons,
support and the three assertions about the regular identity. For the stronger
pointwise assertion, `regularLieComparison` for each datum identifies the two
reduction values on integral parameters. Integrality is preserved both along
the graph and between fields. Thus outside this locus support makes all four
values zero. Finally the matched values for arbitrary corresponding measures
are the reduction values divided by a common positive scalar in each field.
If the factors in the first and second fields are $a$ and $d$, the new
values are $d^{-1}$ times the reduction values, hence $a/d$ times the
first pair. `rescaleReduction` cancels $a$ using positivity. This proves
`CommonScale` even when a stable value vanishes.
