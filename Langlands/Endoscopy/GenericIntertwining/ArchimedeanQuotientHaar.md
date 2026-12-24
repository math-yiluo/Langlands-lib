# Quotient measure from a complementary Haar measure

For a Weyl lift \(w:P\to Q\) with opposite representatives,
`quotientHaar` pushes a measure on \(U=N_Q\cap w\bar N_Pw^{-1}\)
forward by the projection to \(H\backslash N_Q\), where
\(H=N_Q\cap w N_Pw^{-1}\). Given a Haar measure on \(U\), this
construction gives a nonzero, σ-finite Borel measure finite on compact
sets. Its scale is exactly that of the supplied measure under the
complementary coordinates.

The main point of `quotientHaar_right` is invariance under right
translation by **every** element of \(N_Q\). First,
`exists_invariant_measure` uses unimodularity of \(N_Q\) and \(H\)
from `ArchimedeanRadicalModulus` and the compatible quotient measure
theorem to obtain a nonzero regular right invariant measure \(\nu\).
Next, `invertedSection` sends \(\nu\) to left Haar measure on \(U\).
It sends `quotientHaar` to the original measure on \(U\) transported
by inversion, again left invariant because \(U\) is unimodular.
Haar uniqueness shows that `quotientHaar` is a scalar multiple of
\(\nu\), which proves right invariance. No preferred scale on \(U\)
is needed for this argument.
