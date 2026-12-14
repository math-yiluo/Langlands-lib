# A common contracting ray on a local cover

The regular comparison method of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§15 and 19–20, motivates using a family of double cosets at an additional finite place. `exists_kpCoverRay` constructs a common sequence of tests for a family of irreducible admissible representations of a finite central cover of a general linear group. It allows any block shape. For the regular diagonal ray one uses singleton blocks.

The index `none` is the source. Assume that the source has nonzero coinvariants by the lifted unipotent radical. Choose a vector mapping to a nonzero class. By smoothness and `exists_kpBlockIwahoriContractions`, there is a compact open level inside both a prescribed open subgroup and a stabilizer of this vector, with the required Iwahori contractions.

For $l$ blocks, `kpRayScalar` uses uniformizer exponents $l-1,l-2,\ldots,0$. Taking the covering degree power of its lift gives a central element in the covered Levi. Its projected block valuations are strictly increasing. At every positive power use the normalized double coset test of `KPFixedCentreContractingTest`. Its distribution value is a power sum of nonzero complex roots with multiplicity equal to the fixed Jacquet dimension. The chosen vector gives a positive source dimension. The bound by the original fixed dimension and `cover_uniformAdmissibility` give a uniform bound at this level independent of the family index.

Finally equivalent representations have the same character values. `kp_card_eq_of_power_traces` recovers equality of the two cardinalities from equality of positive power sums by the interpolation lemma of `KPFixedCentreRegularMass`. In particular every representation equivalent to the source has the full source dimension. The proof does not assume that representations inequivalent to the source have smaller dimensions.

This is a local result. It requires the nonzero source coinvariants and does not establish a global comparison for the tests.
