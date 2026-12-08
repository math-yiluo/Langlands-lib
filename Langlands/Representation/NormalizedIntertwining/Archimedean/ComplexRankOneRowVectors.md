# Compact row vectors for complex principal series of rank two

`ComplexRankOneRowVectorStatement` constructs a \(U(2)\)-finite vector in
the normalized induction of two character blocks over \(\mathbb C\). If the
angular weights are both \(w\) with an extra integer \(m \ge 0\) in row \(r\),
its compact restriction is
\[
k \longmapsto \det(k)^w k_{r,0}^{\,m}.
\]
The construction works for every spectral twist. The compact restriction is
nonzero, as seen by evaluating at the identity or at `chartCompact 0`.

The determinant power spans a one-dimensional space under right translation.
The row entry belongs to the algebra of compact-finite functions, so the
product and its compact restriction are compact-finite. Multiplication by
a diagonal phase on the left gives the prescribed inducing character.
`complexPrincipalSeriesExtension` extends the resulting continuous function,
and `inducedKFinite_complexSingletons_eq_standard` identifies that extension
with a vector of the twisted induction.

The compact vector is derived from these extension and carrier-identification
results. It gives a test for the signed chart integral on the two-character
principal series.
