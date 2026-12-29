# A single splitting per packet chart

`ChartChoiceStatement` concerns the analytic input `ChartAnalysis` to the
factorization of the packet charts. The comparison of reflections in a
staged induction and that of permutations through a merged GL induction
come from the reduction in AGIKMS §6.2. The choice of splittings is an
internal issue arising from the representation of these inductions by
`PacketCoordinates.Chart.models`.

Fix the charts `Y` of the actual parabolics in range. A `Selection Y` picks
one realized presentation for each chart that has one. This includes the
counting data and splitting through the requirement `Chart.models`. It
imposes no existence condition on the other charts. `Chosen` records the
selected presentation together with its two levels and block count as
indices, so that consecutive inductions can share a level.

Assume the packet at each key in range is multiplicity-free. Then
`ChosenAnalysis C` for any such selection `C` is equivalent to the full
`ChartAnalysis Y`. The comparisons themselves are unchanged. The first
condition asks for a permutation realization and normalized GL row models
for each selected presentation with at least two blocks. The second asks
for a stage realization for every triple of selected presentations with
the specified residual keys and ordered blocks. The equivalence allows
these comparisons to be transferred to arbitrary realized splittings.

The reason is that the normalizer action is fixed by its values on words.
Changing the counting data affects the outer comparison through the
intermediate summand inclusions. Multiplicity-freeness identifies the
corresponding summand by projection. An isomorphism on that summand can
be absorbed by the value coordinates of the outer line. This equivalence
does not assert existence of the analytic realizations.
