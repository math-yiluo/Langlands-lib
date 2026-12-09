# Compact conjugation of determinant-weighted constant terms

For the compact average of a test function, conjugating the argument by
\(a^{-1}\) and multiplying the value by \(\kappa(\det a)\) leaves the value
unchanged when \(a\) lies in the standard maximal compact subgroup. Left Haar
invariance substitutes \(k \mapsto ak\) in the defining integral. Multiplicativity
of the determinant character gives the product of the two weights.

`kappaParabolicConstantTerm_apply_average` writes the normalized weighted
constant term as the integral of this averaged test over the ambient radical.
The same conjugation identity holds for this constant term when \(a\) belongs
to the integral Levi. The Levi modulus is invariant under Levi conjugation.
Conjugation by the integral block diagonal matrix preserves radical Haar
measure, since it preserves the integral radical. Changing the radical
variable by that automorphism reduces the identity to the compact average
identity. This gives the covariance required to absorb a second compact
average in normalized parabolic restriction.
