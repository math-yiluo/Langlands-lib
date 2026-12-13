# A nonsplit pair in finite test families

At a nonsplit place $v$ of the totally real subfield where the unitary datum is quasi-split, there is a unique CM place $w$ over $v$. `nonsplitDivisionChart` identifies the local division group at $w$ with the general linear group over the completion at $w$. The map first inverts `nonsplitDivisionFactor` and then inverts `nonsplitPlaceUnitsEquiv`.

`IsNonsplitChartPair` says that the division function at $w$ and the unitary function at $v$ come from two Schwartz–Bruhat functions by this chart and the unitary chart. Both entries are locally constant and compactly supported. If the two matrix model functions satisfy `ClozelPadicPlace.IsAssociated` for the given Haar measures, the CM product and unitary function match stably at this factor for regular rational unitary elements, with the measures transported to the two factors.

## Origin and proof

The construction connects `HarrisClozelFiniteCoordinates` with `HarrisClozelNonsplitPlaceMatching`. Transport by homeomorphisms preserves the test conditions. The singleton product formula `finiteDivisionProduct_nonsplit` cancels the inverse of `nonsplitDivisionFactor` in the chart. The resulting product and the unitary function are exactly the pullbacks in `isPlaceFactorStableMatching_nonsplit`, which proves the matching claim.
