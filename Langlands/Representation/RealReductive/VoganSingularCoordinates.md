# Prescribing integral coordinates on the singular roots

`ParabolicPair.IntegralDirection` is a split vector taking integral values under every restricted root. For a minimal pair, `exists_integralDirection` realizes any integer coordinates on the simple restricted roots. Surjectivity of simple-root evaluation gives the vector. The expansion of positive roots in simple roots gives integrality there, and negation covers the remaining roots.

Given a fine compact label, `singular_simple` puts the positive singular roots among the simple roots for the chamber ordered first by the even vector and then by the original regular element. In a decomposition of a singular root into two positive roots for this chamber, the even vector pairs nonnegatively with both summands and hence pairs to zero with each. Equal summands contradict reducedness on the singular roots. Distinct summands cannot be opposites since the sum is nonzero, and `singular_sum_eq_bot` rules out their sum being a root.

`exists_singular_direction` therefore prescribes arbitrary integers on the positive singular roots by assigning zero to the other simple coordinates in that chamber. This is an internal application of restricted-root coordinates and singular-root orthogonality for comparing fine compact labels.
