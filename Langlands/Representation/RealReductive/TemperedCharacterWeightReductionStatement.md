# Character integrability from the basic inequality and compact averaging

`Langlands.RealReductive.TemperedCharacterWeightReductionStatement` is a
conditional statement for a linear real reductive group `R`. It assumes
`WeylDiscriminantCompactAverageStatement R` and, for every inner-type
witness `hI` and Borel structure on the norm-one group of
`R.zeroReductive hI`, the statement `TemperedCharacterBasicInequalityStatement`
for that reductive structure. It concludes
`TemperedCharacterWeightIntegrableStatement R` with the same representation
universe as in the basic inequality. This module asserts the implication
and supplies no proofs of the estimates.

The reason for this formulation is the proof of Harish-Chandra,
*Discrete series for semisimple Lie groups II* (1966), Lemma 25, printed
p. 35. His use of the compact average of the inverse Weyl denominator
reduces the integral against a spherical weight to a weighted integral of
`Ξ²`. Apply the character bound of Wallach, *Real Reductive Groups I*
(1988), Corollary 8.6.3, printed p. 322, after restricting the representation
to the norm-one group. The discriminant and length agree there with the
ambient ones. If the bound costs a factor `(1 + σ)^d`, increase the weight
exponent by `d` before using compact averaging. The resulting exponent in
the integral of `Ξ²` can then be chosen sufficiently large for
`RealReductiveGroup.xiSquareWeightIntegrable`.

The implication is internal to the indicated statements. The premises
include the extensions to inner type, including possibly disconnected
groups. The cited arguments motivate the comparison.
