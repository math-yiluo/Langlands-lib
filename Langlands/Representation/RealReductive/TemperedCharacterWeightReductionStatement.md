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
p. 35. He uses the determinant on `𝔤/𝔪` of *Two theorems on
semi-simple Lie groups* (1966), §18, Lemma 35, printed p. 110, to
reduce the corresponding integral to a weighted integral of `Ξ²`. The
conditional comparison here assumes the analogous estimate for the full
Weyl discriminant. Under that additional assumption, apply the
character bound of Wallach, *Real Reductive Groups I*
(1988), Corollary 8.6.3, printed p. 322, after restricting the representation
to the norm-one group. The discriminant and length agree there with the
ambient ones. If the bound costs a factor `(1 + σ)^d`, increase the weight
exponent by `d` before using compact averaging. The resulting exponent in
the integral of `Ξ²` can then be chosen sufficiently large for
`RealReductiveGroup.xiSquareWeightIntegrable`.

The full compact average premise fails for `glReal 2`, as shown by the
rotation calculation on the page of `WeylDiscriminantCompactAverageStatement`.
The conditional implication therefore gives no unconditional proof of
character integrability in general. The counterexample does not address
the character integrability conclusion itself.
