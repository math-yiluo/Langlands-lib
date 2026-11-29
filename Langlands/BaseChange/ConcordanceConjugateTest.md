# Conjugating the ordinary test in a concordant pair

The test `conjugateOrdinaryTest a f` sends `g` to `f (a * g * a⁻¹)`.
Conjugation is a homeomorphism, so this pullback retains local constancy
and compact support. The topological support is contained in the
preimage of the original topological support. An ordinary orbit meets
the new nonzero set exactly when it meets the old one.

The ordinary orbital integrand of the conjugated test is the original
integrand composed with right translation by `a⁻¹` on the centralizer
quotient. Every compatible quotient measure preserves this translation.
The resulting equality of orbital integrals gives
`ConcordanceConjugateTestStatement`, including the vanishing at regular
nonnorms.

At a split place the ordered product of the twisted coordinates can be
conjugate to the given ordinary point. The result lets a cutoff positive
at the ordered product be positive at that ordinary point while
preserving the matching condition and the classes it detects.
