# The complementary vector for the ordinary arithmetic chart

`OutsideOrdinaryStatement` combines the two finite splittings with the
ordinary trace comparison in the argument of Arthur §7.4 and Mok §8.4.
It is an internal implication for a prescribed signed assembly. Its
hypotheses include the Hecke fibre, stable value, stable evaluation and cut
comparison results. The arithmetic data consist of `FiniteData`, an
`OrdinaryOrigin`, its chart, a choice of pair signs with `OddPairs`, and the
distinguished and auxiliary transfer systems.

`Chart.PureComparison` is an additional matching hypothesis with the
following order of choices.

1. Fix a finite set of base places. For every first splitting and every
   additional finite set disjoint from the distinguished and auxiliary
   places, suppose that all places outside the combined sets avoid the
   fixed set and satisfy `GoodAbove`.
2. Supply local sources at the additional places with second countable
   groups and identifications of the adelic factors with their identity
   subgroups.
3. For each remaining coordinate system supply a remaining test space
   satisfying `RemainingTests` and the trace data of `OutsideCharacter`.
4. On the resulting root and test spans, for all the indicated Hecke
   admissibility witnesses and class expansions, supply `CutGenerators`.
   This is the condition on pure tensors, with the same transfer values at
   the variable places for all complementary generators.

The conclusion is a component vector nonzero at the shifted origin
satisfying `OutsideSquares` for the specified transfers and signs. Neither
the choice of a detecting square nor an ordinary average is required as an
input. The statement leaves the construction of the chart and the pure
comparison open.
