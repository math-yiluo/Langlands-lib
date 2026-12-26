# Proof of the two filter identities

The module proves `traceGermImage : TraceGermImageStatement`.

The private lemma `support_eq_local` first identifies the dual of the test quotient near the whole set, `geometricAt A (regularNear A p C)`, with `supportedOn A p C`, the sum of the duals for individual fibers. Each summand is contained in the former dual by restriction of neighborhoods. Conversely, if a test annihilates the sum, it vanishes near each fiber by the double annihilator property for subspaces of tests. The complement of the image of its nonzero regular evaluations is then a neighborhood of the whole set. The sum of the individual duals is finite dimensional because it lies in the dual of the given finite dimensional test quotient. Taking annihilators again gives the reverse inclusion.

The range condition for a Shalika representative now puts every value in the supported space. For stable arguments (`eventually_stable`), testwise agreement near the support gives eventual vanishing on each test in `stableKernel`. The finite dimensional range allows `Germs.uniformGermAnnihilation` to replace these individual neighborhoods by a single neighborhood for the full kernel. This puts the images of sufficiently close stable distributions in the stable part of the supported space.

Finally `image_of_lifts` uses each `HasGermLifts` conclusion of `traceGermLifts`. Every neighborhood restricted to the indicated set contains a lift of every member of the target. Together with eventual membership in the target, this gives equality with its principal filter.
