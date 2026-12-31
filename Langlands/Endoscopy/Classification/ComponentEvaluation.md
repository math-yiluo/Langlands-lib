# Test components of the localized GL evaluation

`ComponentAverages` separates the connected component sum from its other coset in the full quotient. This module derives the corresponding restriction of the distinguished test in `DiscreteSamples` from the geometric support condition and independence of the GL presentation.

`partTest` keeps the part of a test on a given component. The two parts have the stated supports, and `partTest_trace` adds their ordinary irreducible character values. `PlaceMatch.replicate_det` reindexes the dimension-weighted sum by the matching of blocks. Equality of the block labels includes equality of dimensions, so the local determinant of the replicated vector equals the global determinant.

For an even orthogonal key, subtracting the part specified by the determinant leaves a test on the opposite component. Its source orbital vector vanishes by `DiscreteSamples.opposite`. Thus `vector_part` identifies the two source vectors. In `gl_part` the chosen local representative has the same determinant as the replicated one, since the local determinant descends to the full quotient. One may therefore keep the entire GL presentation when restricting the test. `evaluates_iff` identifies its trace with the prescribed evaluation on the restricted test, using zero trace rows, the principal kernel and ECR1 in strictly smaller degrees.

`coset_part` applies this calculation to each summand of a translated connected average. Adding a determinant-zero representative preserves the determinant of the translating vector. Hence one restriction works throughout the sum with arbitrary fixed coefficients. This addresses the distinguished GL factor only. The spectral side and the other test factors still require comparison.
