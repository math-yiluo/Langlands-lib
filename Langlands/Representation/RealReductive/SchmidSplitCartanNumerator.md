# The split-Cartan numerator in Schmid's character identity

Schmid's formula (72) on the negative split chamber uses the Weyl term
\(\epsilon(w)e^{c_\gamma w\lambda}\) if \(w^{-1}\gamma\) belongs to the positive
system. Otherwise it uses \(-\epsilon(w)e^{c_\gamma s_\gamma w\lambda}\).
The definition `schmidSplitCartanNumerator` takes the inverse root image, the
Weyl sign and the evaluations of the two exponents as input maps on a finite
index set.

The theorem `schmidSplitCartanNumerator_sub_of_flip` compares the numerators
for \(S\cup\{\beta\}\) and \(S\cup\{-\beta\}\), where \(S\) contains neither
sign. The proof subtracts the indexed terms individually. If the inverse
root image is \(\beta\), the difference is the Weyl sign times the sum of
the two exponentials. If it is \(-\beta\), the difference is the negative
of that term. Every other index contributes zero. The surviving sign
agrees with positivity in \(S\cup\{\beta\}\).

The definition `schmidSymmetricDenominator` is the product of the
factors \(e^{c_\gamma\alpha/2}-e^{-c_\gamma\alpha/2}\).
The theorem `schmidSymmetricDenominator_flip` expands the two products
at the reversed root and uses linearity of the root evaluation there.
The theorem `schmidSplitCartanCharacter_sum_of_flip` combines these two
calculations to obtain the quotient in (74), with the common factor
\((-1)^q\) passed as `parity`. Its inputs are the numerical quantities in
the two instances of (72).

[Wilfried Schmid, *Two Character Identities for Semisimple Lie Groups*,
Lecture Notes in Mathematics 587 (1977), pp. 218–219, formulas (72) and
(74).](https://doi.org/10.1007/BFb0087922)
