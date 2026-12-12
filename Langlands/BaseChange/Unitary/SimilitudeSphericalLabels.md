# Weyl labels of the spherical constituent

The reduction `unramifiedSimilitudeSphericalWeightSeparation_of` takes two hypotheses on the datum. They are the spherical subrepresentation statement for antidominant induction and the unitary principal series irreducibility statement. From them it derives `UnramifiedSimilitudeSphericalWeightSeparation`, for both groups and their standard Levis. This follows the Levi argument of Labesse, Duke Math. J. 61 (1990), Proposition 8, pp. 525–526.

For an antidominant character choose the Levi defined by the level sets of its real parameter within the ambient blocks. Its Weyl group contains the absolute stabilizer in its image by `SimilitudeLevelLevi`. The principal series induced from the corrected restriction of the character to this Levi is irreducible by `SimilitudeLevelCharacter` and the unitary hypothesis.

Apply `BorelEmbedding.exists_sphericalLabels` to the inclusion. The Jacquet computations give finite Weyl groups and the necessary filtrations. Iwasawa decomposition, the product decomposition of the upper unipotent group and Weyl invariance of the half-modulus ratio give the restriction hypotheses. The resulting labels of a spherical subrepresentation contain the entire absolute stabilizer. The nested Levi construction gives the same conclusion when the ambient group is itself a standard Levi.

Finally `sphericalWeightSeparation_of` combines this inclusion with the subrepresentation hypothesis and the Jacquet filtration to separate the characteristic weight. The existence clauses for matrix root data are inherited from the subrepresentation hypothesis. Characteristic zero ensures that $2$ is a unit over the base field and in the étale coefficient algebra.
