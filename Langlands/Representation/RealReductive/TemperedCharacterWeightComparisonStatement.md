# Comparison of a tempered character with the reciprocal Weyl denominator

`TemperedCharacterWeightComparisonStatement R` is an implication with two
hypotheses and conclusion `TemperedCharacterWeightIntegrableStatement R`.
The algebra, group and representation universes are independent.

* `WeylDiscriminantWeightIntegrableStatement R` gives a finite integral of
  the extended reciprocal Weyl denominator against `Ξ (1 + σ)^{-r}` on
  the norm-one group, for some `r ≥ 0` depending on the Iwasawa coordinates
  and the Haar measure.
* For every witness `hI` of inner type and Borel measurable structure on
  the norm-one subgroup of `R.zeroReductive hI`, the basic inequality
  `TemperedCharacterBasicInequalityStatement` holds for `R.zeroReductive hI`.

The comparison isolates an elementary implication in the argument described
in `TemperedCharacterWeightIntegrableStatement`. Restricting the character
to the norm-one group gives a bound for `√|D| |Θ|` with a polynomial loss
`(1 + σ)^b`. The geometric hypothesis implies regularity almost everywhere,
so division by `√|D|` gives a majorant for the weighted character at
exponent `r + b`. The form of the character bound is motivated by Wallach,
*Real Reductive Groups I* (1988), Corollary 8.6.3, p. 322. The geometric
hypothesis isolates the integral suggested by the uniform orbital estimate
in Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Theorem 5, p. 32. The implication uses both estimates in their stated
inner-type scope.
