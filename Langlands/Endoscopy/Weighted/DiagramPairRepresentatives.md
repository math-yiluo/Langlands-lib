# Simple representatives for the two adjacent reflection blocks

The Weyl word calculation in the comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164, uses reflection blocks in a chamber adapted to a restricted root. This module derives the simultaneous matrix identities for a multipliable root from separate simple representatives.

For a projected absolute word, `Singles` describes a family of simple lifts indexed without repetitions. `Pairs` describes adjacent pairs of simple lifts, each accounting for both legs and their sum. In both cases the data include normalization, invariance of the conjugating element, orthogonality across distinct indices, coverage of the inversion fibre and the individual matrix values after transport. The product theorems apply `Normalized.simple` and `Normalized.adjacent` to the corresponding projected word. In particular the triple for each pair retains the order first, second, first.

`PairRepresentatives` assigns homomorphisms from $\mathrm{SL}_3(K)$ with mutually commuting images to the highest lifts. Its torus conditions are the two individual simple coroot evaluations. Applying `Projected.diagonal` to each family proves both simultaneous torus identities. The outer word is the product of the longest representatives by the triple formula, using the identity conjugator.

For `cornerLift` the inner simple representatives are scaled highest-root reflections. For `matrixLift` they are the images of the reflection under the pinned homomorphism, rescaled using the two leg coefficients of the given `PairPinning`. The formula for single inversions supplies the required inner word in each case. The constructions assume the indicated simple representative data and do not require a separate product identity for either word.
