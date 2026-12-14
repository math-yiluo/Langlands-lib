# Functions in a nonsplit chart

Let $v$ be a nonsplit finite place of the real subfield at which the unitary datum is quasi-split. `nonsplitDivisionFunctions` transports a Schwartz–Bruhat function on the local general linear group to the unique CM place over $v$ via `nonsplitDivisionChart`, with zero entries elsewhere. `nonsplitUnitaryFunction` transports a Schwartz–Bruhat function on the quasi-split unitary model via the inverse of `nonsplitPlaceUnitaryEquiv`.

## Origin and proof

`nonsplit_matching_measures` takes Haar measures on the two matrix models and proves that their images under `nonsplitPlaceUnitsEquiv` and `nonsplitPlaceUnitaryEquiv` are Haar. These same images give `IsMatchingFactor` at $v$ for every pair satisfying `ClozelPadicPlace.IsAssociated` with the original measures. This specializes `IsNonsplitChartPair.matchingFactor` from `HarrisClozelMatchingFactors`. Evaluation of the function update gives the CM entry. Temporarily extending the transported unitary function by zero to the other places gives the required chart pair. The assertion assumes association of the original functions.
