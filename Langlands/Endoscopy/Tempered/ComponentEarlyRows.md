# Three constructions at the tempered step

This module gives a conditional reduction at fixed standard degree for
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.5–1.6, 1.10 and Hypothesis
5.1.1. It uses the [component criterion](../Classification/ComponentSystem.md)
for temperedness of representations, including the abelian index-two case.
The comparison data and the implications in `RowPrinciples` are inputs.

## Local alternatives

`ComponentRows` allows the following choices separately at each parameter.

* At one distinguished proper presentation, provide
  [`ComponentInductionInput`](ComponentInducedStage.md) and a comparison
  row for each word with trivial permutation. `componentStageOfRows` uses
  the word implication, the single-pair implication and central exchange.
  It obtains the residual packet facts from strictly smaller degrees.
* For any proper induction, supply a normalized model and a component action
  with [`ActionInput`](ActionTempered.md). The marking and general step
  implications give the relations through `componentStageOfAction`. This
  allows general linear blocks outside the self-dual range.
* For an [isolated packet](IsolatedCounts.md), give an assignment, a bound
  of one on the **total** copies of each irreducible across the characters,
  component temperedness on the support of the counts, principal and ordered
  tests, and presentation data distinguished at the identity parabolic.
  `free_iff` and `component_iff` transfer the two spectral conditions to the
  packet. `Comparisons.character` gives the pairing and character relations.
  `alir_of_whole` uses packet return and the second character relation to
  give the local intertwining relation.

`ComponentRows.stage` gives the relations, multiplicity one and component
criterion in each case. In both proper cases it also obtains full-center
temperedness. In the last case, `Presentations.proper` would carry a positive
length to the identity presentation, whose length is zero. Thus the stronger
temperedness assertion follows whenever any positive-length presentation
exists. The isolated option imposes no assumption about distinct good blocks.

## Induction boundary

`ComponentEarlyRows` requires the restricted comparison under `Below` and,
with this comparison available, the local alternatives for every tempered
parameter of every group of the given degree. The former implication has
the form supplied by [the critical step](CriticalStepStatement.md).
`early` applies the pointwise result and keeps the three conclusions needed
by `LocalSystem.ComponentEarly`. `inputs` uses `componentBoundary` to give
the packet input of Hypothesis 1.10.4, the smaller Levi packet input and the
component version of Hypothesis 5.1.1. All three concern one local system.
The proof does not use a late comparison at the current degree.
