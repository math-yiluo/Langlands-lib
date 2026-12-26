# Local induction from the two pure ranges

This is a consequence of the conditional packet constructions in
`PadicCoRows`, the small-degree calculation of `SmallDegreeRows` and
the extraction in `LateComparisonProof`. The order of the hypotheses
comes from Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.10,
especially Hypothesis 1.10.4, Theorem 1.10.5 and Remark 1.10.6.
The degree cutoffs and the following reduction are internal consequences.

`LocalSystem.PureRowsThrough` retains the tempered rows up to a bound
and the auxiliary co-tempered data at those indices. The latter can use
full conclusions at smaller degrees and Hypotheses 1.10.4 and 5.1.1.
`PureRowsThrough.toRows` converts them to `PadicRowsThrough` through
degree three given dimension preservation for conjugate duals at bound
three. The subsequent direct proof needs that condition less often.

* `PadicCoPrinciples.beforeLate` works at a single index below or at the
  bound. It assumes the full conclusions strictly below the index and
  the mixed comparison at this index. The binary principle yields the early
  stages and tempered unitarity. The co-tempered calculation yields the
  scalar and distributional stages. The general step uses those character
  and distributional relations to recover all rows, the even action on
  mixed parameters and normalized induction on proper mixed parameters.
  The endpoint identity transports the row relations to point relations.
  The resulting local assertions precede the hypothesis on positive forms
  for proper non-tempered parameters.
* Given those positive forms, the same result supplies `PadicAt`.
  A non-tempered parameter has positive degree, so outside `GlobalCase`
  it must be proper. For the global case, the final implication in `PadicAt`
  uses the second character identity to extract the unsigned comparison
  from the earlier one. Discreteness on that fibre gives unitarity.
  The spectral conclusion still has to be supplied separately.
* `pureStep` eliminates both the mixed and proper inputs through degree
  three using purity and the block criterion. `belowFour` uses this step
  by well-founded induction strictly below a bound of at most four. For
  each earlier index `PadicPrior` provides the earlier fibre and the final
  spectral implication. The degree-three block criterion, hence the
  dimension condition, is needed here only when the bound is four.
* `smallPackets` stops after the local assertions at a bound of at most
  three. Each parameter is tempered or co-tempered, so multiplicity one
  follows from the corresponding pure stage. The result includes both
  versions of the relations, the scalar assertion for the co-tempered range
  and unitarity for the tempered range. It requires no dimension condition
  on conjugate duals.

The comparison rules `PadicCoPrinciples`, the local data and the prior
comparisons are hypotheses. The argument uses neither `PadicStagesStatement`
nor `OrdinaryInductionTraceStatement` as an additional premise.
