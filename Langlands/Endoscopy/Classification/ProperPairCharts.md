# Constant terms on an ordered pair of factors

The proper induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.10 leads to two different ordinary constant terms in the ordered character identity of §1.6. One acts on the full test at the source. The other acts on a connected test on one of the twisted factors. This module relates these maps to ordered descent.

## Maps on tests

`SliceChart` keeps the topology assumptions and the ordinary `OriginChart` at a positive presentation for the given operator model. `descend` evaluates the full constant term against the inducing character. `slice` is the corresponding operation on connected tests. Neither map involves a choice of summands of the induced representation.

For `FactorPair.send`, take the chart at the presentation on the changing side. Transport the connected test to the upper key, apply `slice`, then transport the result from the residual key to the prescribed lower side. On the other factor transport along equality of keys alone. The order of the two tests is unchanged.

## Character comparison and descent

Given a realization at this presentation, `SliceChart.step` uses `realizes_iff` to obtain an assigned decomposition. `FactorPair.ordered_step` constructs an ordered induction step and checks both its side and its entire map on tests by cases. `FactorPair.value` now follows from the ordinary induction trace formula and `OrderedStep.value`.

`FactorDescent.of_pair` applies this construction to an upper representative with its pairs placed together. Compatibility below the ambient degree supplies the required realization except possibly at the zero class in full degree, where a separate realization hypothesis remains. For the charts at the source and the changing factor it assumes that matching descends to the prescribed residual embedding after applying `descend` and `send`. It yields `FactorDescent` for that representative. This last matching assertion is a geometric input.
