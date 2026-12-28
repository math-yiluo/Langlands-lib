# The source extension at every initial pair

For the common family with original Levi $M$, assume the group bound for $M$ and that the integral points of the diagram model map to the level subgroup of the source extension. The bound follows from `DiagramReference.levi_bound` for a twisted Levi model. The parameter in `Refined.SourceParameter` refers to the original Levi and its own derived cover.

`CommonTwists.torsionCoordinate` uses the integral twist representative to express its torsion point as the translate of the hyperspecial origin by an integral point. Equality in the twisted Levi follows by injectivity of the given inclusion.

`SourceParameter.trivial_cover` applies the abelianization parameter to the geometric image of a rational point of the cover. It is fixed under Galois and the projection agrees with the rational map. Thus the character is trivial on this image. `exponential` now follows from `CoverDifferential.character_exponential` and triviality on the given level. For `initial_trivial` the geometric exponential graph gives topological nilpotence and the required rational exponential identity. Evaluating the two left translations gives `initial_lift`, equality of the source extension at the initial pair with its value at the hyperspecial origin.

Consequently, assuming the relative pinning constant is one, `LeviData.one_iff_origin` reduces the normalization at any twist to the same equality of the target lift at the original argument and the source lift at the origin. `one_of_conjugate` suffices when the source origin has value one and a conjugate of the target argument lies in the normalized target coset, provided the conjugator and its twist have the same target character. This last assertion uses the conjugation formula in `ExtendedCharacter`.
