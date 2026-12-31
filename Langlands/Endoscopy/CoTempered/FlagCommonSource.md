# One family for reordering and the product comparisons

This construction supplies a common input for two steps of the comparison of induced modules in AGIKMS, Theorem 6.5.1 (p. 114). The first compares the reordered module at nearby parameters. The second needs four normalized products at generic imaginary parameters.

Fix an ambient set of parabolics containing the visited ones, with measures on the radical quotients. `commonSource` requires the compact horizontal lift, the scalar comparisons, entire quotient presentations of the factors on the visited pairs and an entire multiplier nonzero somewhere. It uses these data to form the six individual unnormalized entries. Assume that the measures agree with theirs, that the initial sets have the overlaps in `InitialPair.Overlaps` and that the missing ordered pairs have individual continuations as in `InitialPair.Remaining`.

The source series gives closedness of the Levi and smoothness of each twist. `arrows_mem` and `visited_picture` give flat extensions and Iwasawa decompositions for the gluing. Apply `InitialPair.assemble` and choose the resulting family. The common integral formulas and the scalar comparisons give the six initial tests by `initialTests`. The result stores meromorphy and the open-set integral formulas on the entire ambient set.

`CommonSource.quotients` restricts meromorphy to the visited set. Given `SourceAxisLaws` for the assembled family on the ambient set, `comparison` gives the first reordering comparison by generic inversion. Under the same hypothesis, `products` applies the normalized initial tests and yields the four products on the imaginary locus away from one analytic zero set. The imaginary-axis laws and the choice of factors and measures remain inputs.
