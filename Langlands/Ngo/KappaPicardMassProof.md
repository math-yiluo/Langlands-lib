# Proof of the weighted mass formula in Lie orbit coordinates

`Langlands.Ngo.kappaPicardMass` proves `KappaPicardMassStatement`. This is the passage to Haar volumes in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Proposition 8.2.5, pp. 144–146, assuming the Picard presentation and the pointwise comparison of weights. The Lean proof does not follow Ngô's decomposition of the groupoid by classes $\xi$; it applies the general local mass formula `Counting.localMass` once, with the full weight.

## The general presentation

`PicardPresentation.weighted_mass` proves the formula for any `PicardPresentation` and any weight on rational orbit invariants that agrees with $\omega$ on transporters. It applies `Counting.localMass` with the following inputs.

* The stabilizer of the base point in the extended group is commutative, since the isomorphism `c` of the presentation maps the points of the commutative centralizer onto it.
* The Picard projection is `picardProjection` through `c`. Its surjectivity, its compatibility with the automorphisms and the Lang equation on its kernel are `picardProjection_surjective`, `picardProjection_aut` and `picardProjection_lang`; the last uses the integral Lang hypothesis of the presentation. Since `c` is surjective, the action on cosets supplied by the presentation is the action through this projection.
* The homeomorphic group isomorphism `stabilizerCoordinates` carries the rational centralizer points to the stabilizer of the base point in the rational group of $\sigma$. The Haar measure $dt$ is pushed forward along it; `isMulRightInvariant_map` and `ContinuousMulEquiv.isHaarMeasure_map` keep its invariance.
* `normalized_map` gives the normalization of the same orbital family in these coordinates, and `stabilizerCoordinates_conj` gives the conjugation identity required by `Counting.localMass`.

The formula of `Counting.localMass`, applied to $\omega$ and the given weight, expresses the weighted cardinality as the volume of the kernel of the projection times the κ-orbital integral of the unit test. `kernelAt_volume` pulls this volume back along the isomorphism, and the third clause of `picardProjection_kernel` identifies the pulled-back subgroup with the integral points of the model.

## The Lie orbit

`kappaPicardMass` specializes `weighted_mass` to `PicardData.presentation` and to the weight `lieOrbitWeight` of the given character. The hypothesis `MatchesWeight` is the required agreement on transporters. By definition, the weighted cardinality is `PicardData.weightedCount`, and the orbital integral is `kappaLieIntegral`.
