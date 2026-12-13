# Simultaneous contractions on the cover

`LocalSplitData.ConjugationInChart J g` asks that conjugation by the inverse of `g` take the lifted subgroup over `J` into the range of the local splitting. This is the extra condition used to transport the Levi inclusion in `IsIwahoriContraction` when the conjugating element need not be central in the Levi.

The transport lemma adapts `LocalSplitData.lift_isIwahoriContraction`. An element belongs to the lifted subgroup exactly when it is in the chart and its projection is in `J`. The chart condition supplies the former for the conjugated Levi part, and the contraction downstairs supplies the latter. The two radical sections transport the factorization, conjugation inclusions and exhaustion. Continuity of the opposite section transports contraction into an arbitrary open subgroup.

`kpHasSimultaneousIwahoriBasis` lifts a common basis for the projections of a finite family in a covered standard Levi. Intersect the prescribed neighborhood with the inverse images of the splitting chart under all the inverse conjugations. This is still a neighborhood of one. Use continuity of the splitting and of the two canonical radical sections to choose a common subgroup downstairs small enough for transport. Its lift works simultaneously for the whole family.
