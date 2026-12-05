# The quotient measure in inversion coordinates

Let \(U\) be the block radical of \(P_B\), \(U'=w_\sigma^{-1}U_{\sigma B}w_\sigma\),
and \(H=U\cap U'\). For the coordinate permutation \(\tau\) of \(w_\sigma\), the
inversion subgroup is \(N_\sigma=U_0\cap\tau U_0^-\tau^{-1}\), where \(U_0\) and
\(U_0^-\) are the full upper and lower unipotent subgroups.
Conjugating the upper unipotent factorization gives a homeomorphism
from \(N_\sigma\) to \(H\backslash U'\).
`inversionQuotientChart` realizes this map with the representative
`inversionSection`, obtained by conjugating the inversion matrix by
\(w_\sigma^{-1}\). `inversionMeasure_eq_map` identifies its pushforward of
the product-coordinate measure with `inversionMeasure`.

In the matrix-entry coordinates, right translation by an inversion
matrix is a triangular translation with respect to the ordering by
root height. The coordinate product of copies of the given additive
Haar measure is therefore right invariant. The proof of
`exists_isCompatible_inversionMeasure` first obtains a compatible quotient
measure using the compact open subgroups of \(U'\). After transport through
the factorization, right Haar uniqueness on the inversion subgroup identifies
this measure with a positive multiple of the coordinate measure. Scaling
the Haar measure of \(U'\) by the reciprocal constant gives compatibility
with the prescribed measure, as required for the integral in the statement.
