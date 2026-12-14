# Compatible levels for spectral comparison

`SimilitudeTensorRefinement` specifies smaller open subgroups which agree with the original level outside the retained set. Its `tensorLevel` uses `SimilitudeTensorLevel.shrink` to preserve the measures. Its `test` reinterprets the same tensor there. Bi-invariance restricts to smaller subgroups and the indicator in the tensor formula is unchanged.

`exists_stable` imposes a given open subgroup in local coordinates at a retained place. Intersect the old subgroup with the inverse image of the desired one, then apply `exists_periodic_sublevel` to the action of the scheme automorphism. The intersection of the inverse images over one period is open and stable. All other levels stay fixed.

For isolating tests, `exists_sectorLevels` applies this construction to the identity and the cyclic generator, whose period follows from the cyclic datum. `refineLevels` transports the isolating data to these levels. Since the tests and measures are unchanged, the support, matching and nonvanishing assertions apply directly. The resulting levels meet the two local level conditions in `SimilitudeIsolatingTests.exists_sectorPair`.
