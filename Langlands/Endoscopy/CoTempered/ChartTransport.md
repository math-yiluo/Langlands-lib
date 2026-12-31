# Transport of operator descents to every splitting

`ChartTransportStatement` is an internal reduction for the packet charts in
`ChartCuts`. A choice `C` selects one splitting in each nonempty chart.
`Chosen` records the resulting presentation, including its levels and its
ordered list of inducing blocks.

* If every selected presentation with at least two blocks admits normalized
  permutation comparisons (`ChosenPermutations`), all presentations from
  the charts admit them (`ChartPermutations`).
* Suppose each packet in range is multiplicity-free. For a direct induction,
  its initial segment and the remaining one-block induction, assume `StageMaps`
  whenever all three presentations are selected, the residual keys agree
  as in `ChosenStageMaps`, and the ordered blocks match. Then the analogous
  assertion holds for all presentations from the charts (`ChartDescent`).

The two implications isolate the effect of changing a splitting. The
permutation comparisons only change how a summand is viewed in the direct
induction. For a cut, changing the intermediate splitting also changes the
projection onto a middle summand. Multiplicity-freeness separates that
summand from the others. Neither implication asserts that the required
operator comparisons exist on the selected presentations.
