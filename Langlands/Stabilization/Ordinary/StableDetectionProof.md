# Stable detection by relevant height rows

`stableDetection` proves `StableDetectionStatement` for the ordinary height rows. The argument uses the given density on the local height fibres and therefore needs no further application of ellipticity.

Fix a realized test. `exists_targetAmbient` provides a continuous function on the product of the designated local components, agreeing with the realization on the height domain and having coordinatewise compact support modulo the center. For a regular tuple in the height domain, `target_sum_eq_jointSum` identifies the unweighted sum of `targetClassical` over `targetReps` with the sum of joint integrals of this function. Indeed, the product of the local transversals parametrizes `targetReps` bijectively, since the component label at each place is fixed. Every conjugate in every term belongs to the height domain by `targetConj_domain`, so extension by zero gives the ambient function there.

For a sequence on the same local height fibres, `tuple_domain_of_height` ensures that this identification also holds at every term of the sequence. If the local centralizers are fixed, `Slice.tendsto_jointSum` applies, using the closed embeddings `regular_closedEmbedding` for the auxiliary group. Thus the unweighted sum converges to the one at the original tuple.

The reduction `stableDetection_of_tendsto` in `HeightRowsReduction` uses density to choose such sequences of relevant rows. Their stable integrals vanish by hypothesis. Their weights are nonzero, so their unweighted sums vanish, and the limit gives the same conclusion at the original tuple. The supplied stable normalization and the regular normalization then give stable nullity of the test.
