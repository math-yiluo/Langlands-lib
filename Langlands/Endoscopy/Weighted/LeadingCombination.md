# From face comparisons at a fixed test to the position identity

This is a conditional assembly of the face expansion in Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, pp. 1807–1809. The goal is `LeadingBlockStatement`, which gives separate evaluations over the two fields with the same coefficients and test data.

`LeadingFan.Charts.FaceProjection` records a common map from the height space of the descent parabolic to that of the face parabolic of the centralizer. It requires that the map take the height vectors to the specified height vectors on both sides, and that each offset factor be invariant under the Levi and unipotent factors of the descent parabolic. The map need only be a function for this argument.

`leadingBlock_of_faces` assumes splitting at zero, height difference invariance over both fields, common chamber data, height motion, existence of the indicated projections with invariance, and a comparison of individual face terms. The last hypothesis requires `CommonAt` for the prescribed centralizer test. In particular the leading test is fixed throughout the sum. The hypotheses on projections and face terms are given explicitly in the theorem.

The proof gets a common fan from the chamber hypothesis. Each special base supplies a maximal split torus in the chart. Height motion then gives one pair of Levi offsets valid for every subsequent motion from the centralizer position. The projection hypothesis supplies the left invariances at these offsets. `Charts.positionValue_eq_sum` computes the two position integrals on the common index sets, using the product integrability hypotheses of `LeadingBlockStatement`.

For each nonzero coefficient, `LeadingLeviOrbit` provides regularity, the containment of the stabilizers and the orbit and unipotent Haar measures. `LeadingFan.Pair.integrable_offset` supplies both integrability proofs. The face comparison now gives common data for this summand. `CommonAt.sumFaces` adds the leading coefficients and concatenates the lower terms with their descent multipliers. `CommonAt.exists_block` forgets the prescribed test in the conclusion.
