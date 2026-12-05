# Galois covariance of the cyclic induction transfer factor

Henniart–Herb, §§3.2–3.3 and §3.10, printed pp. 139–140 and 144, use a
positive discriminant ratio and a unitary character factor. On the common
regular locus, applying the generator entrywise leaves the ratio unchanged.
The larger-group matrices are conjugate, and the discriminants in the
smaller group are Galois conjugates with the same norm.

Applying the generator to the two matrices in a resultant applies it to
the resultant. Since the powers of the generator commute, the same
property holds for the ordered resultant product. Its previously
computed sign therefore multiplies the descended unit. Evaluating the
character gives the character of the determinant of the Galois
conjugator (`inductionTransferFactor_entrywiseAut`, for a point with
regular semisimple image). Iteration gives the formula for a power of the
generator (`inductionTransferFactor_entrywiseAut_pow_galoisConjugator`).
The Library lemma `inductionTransferFactor_entrywiseAut_pow` in
`Langlands.BaseChange.CyclicInductionGaloisConjugacy` states the same
covariance with the factor written as a power of `κ(inductionSign m d)` and
without the regularity hypothesis. The form here, through the determinant
of the Galois conjugator, is the one used by the localized matching tests.

The character value on the descended unit has absolute value one. When
the transfer factor is multiplied by its complex conjugate this contribution
cancels. Squaring the real ratio of square roots then gives the ratio of
the two residue-normalized absolute discriminants
(`star_inductionTransferFactor_mul`).
