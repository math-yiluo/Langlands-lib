# Proof of the regular Harris stable orbital comparison

`harrisNormOneRegularOrbital` applies `harrisNormOneStableOrbital` to the
supplied stable class measures. Regular semisimplicity passes to each
representative and through normalization. Positive multiplier ensures
that a root of the normalized matrix has squared norm one exactly when
the corresponding root of the original matrix has squared norm equal to
the multiplier. The regularity comparison then transfers the vanishing
of each nonelliptic orbital integral.

For an elliptic class, `harrisNormOneCompactDiagonal` gives a bijection to
the diagonal orders in the maximal compact subgroup. Conjugation
transports the centralizer measure, and left translation transports the
quotient measure. The transported pair satisfies the same Weil formula
and gives the same orbital integral. Each regular sign is one and
`harrisRegularEllipticCentralizerVolume` identifies each transported mass
with the compact-form mass. Conjugation also commutes with restoring the
common central scalar, which gives the stable class assertion for the
rescaled points.

These are the measure and conjugacy comparisons for the orbital formulas
of the index functions constructed in Labesse, *Pseudo-coefficients très
cuspidaux et K-théorie* (1991), §2, pp. 609–611, and the stable orbital values in
Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), §3, pp. 658–659.
