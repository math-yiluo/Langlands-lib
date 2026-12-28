# Transfer images on the span of matching finite factors

This module derives a test for the original transfer image in the extended product coordinates of Arthur, *A stable trace formula I*, §§8 and 10, pp. 104–105, 108–109 and 139–140, and *A stable trace formula II*, §2, pp. 18–22. The test also applies when the unit value at the added index is zero.

`MatchingFamily.Inputs.matchesAt_insert` proves that adjoining matching local factors preserves matching at finite stages. First commute the local quotient maps with insertion. The transfer graph on the quotients is a tensor of the local graphs. On old indices it acts on the original tensors. At each new index use the local matching equation. Tensor induction gives the conclusion for arbitrary original tensors.

`RealizedTransfer.Level.insertedPairs` is the complex span of pairs of added functions realized by such local factors on the source and auxiliary group. The auxiliary function uses the block comparison with the tests built from its levels. Both functions must lie in the respective added test spaces.

For `Realizes.inserted_eval`, lift the original test to a matched finite pair. Use the exact target representative supplied by this lift and insert a generating pair. The two basis matching laws compare the evaluations at the two stages. `LocalLabels.eval_insert` computes both enlarged evaluations on the unipotent part. This step requires no stable nullity assertion for insertion of arbitrary tests. Linearity in the pair finishes the calculation on the span.

`Realizes.image_of_inserted` compares the weighted entries at the original ambient identity index using Weyl constancy and local variation there. If the ambient added distribution detects the first component, the original transfer has exactly the prescribed image and the two added evaluations coincide. The hypotheses include the realized restriction maps, finite transfer inputs, original existence and basis matching, a factored enlarged image, the specified identity parts and a detecting pair. Existence of a detecting pair is a separate issue.
