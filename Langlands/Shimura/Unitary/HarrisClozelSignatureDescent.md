# Joint descent from one unitary signature coefficient

`HasUnitaryDescent` asks for a single closed irreducible subrepresentation of the canonical unitary action satisfying `HasFiniteDescent` for the presentation and `HasCohomologicalDescent` for the cuspidal realization and signature charts.

The lemma `signatureDivision_infinite` identifies the infinite product in the division signature test with `realBaseSignatureTest` pulled back by regrouping. The identity holds for any finite factors. It follows by reindexing the product along `signaturePlaces` and evaluating each factor with `signatureDivisionTests_apply`.

## Origin and proof of the descent criterion

`hasUnitaryDescent_of_signatureCoefficient` assumes the division hypothesis, rank greater than one, regular infinitesimal character, a corresponding Clozel coefficient and signature tests. The unitary spectrum test must have the prescribed infinite measure and function, identity twist and trace class, with a nonzero coefficient at a part satisfying finite descent.

Take that part as the witness and use `TraceSpectrum.closedIrreducible`. The measure is Haar by `signatureInfiniteHaar_isHaar`. Apply `exists_cohomology_of_signatureCoefficient` to the nonzero coefficient, then `hasCohomologicalDescent_of_one` to obtain the universal cohomological clause without changing the subrepresentation.
