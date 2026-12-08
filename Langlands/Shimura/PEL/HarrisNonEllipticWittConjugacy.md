# Witt Levi representatives of the regular non-elliptic classes

The type `HarrisWittLeviRepresentative` records a norm-one conjugator and a
regular semisimple parabolic point in the Witt Levi. The parabolic point is
the normalization of the conjugate, and every element of the norm-one
centralizer of the conjugate lifts to the Witt Levi. The theorem
`nonempty_harrisWittLeviRepresentative` supplies this data for every regular
non-elliptic real point.

The proof uses the hyperbolic pair in `NonEllipticFrame`. The split element
has eigenvalues \(2\) and \(1/2\) on this pair and \(1\) on the complementary
coordinates. The norm-one centralizer of the original point commutes with the
split element by `NonEllipticFrame.sliceCentralizer_le_splitPoint`, and the
original point commutes with it by the diagonal construction of the frame.

At the distinguished place, two swaps match the indices of the hyperbolic
pair to the first and last Witt coordinates. In those coordinates the boost
of parameter \(\log 2\) has the same diagonal, by
`harrisBallBoost_matrix_witt`. The permuted eigenframe and the Witt basis
give a complex linear conjugacy. Both matrices preserve the signature form,
and the eigenvalue \(2\) has squared modulus different from \(1\).
`exists_signatureUnitary_semiconj` therefore gives a signature-unitary
conjugator. Lifting it with identity matrices at the other places gives the
norm-one conjugator.

The conjugated split element now separates the three Witt weights. Commutation
with it gives membership in the Witt Levi by
`exists_harrisRealWittLevi_of_commute`. Normalization divides by a central
scalar, preserving this commutation, and `isRegularSemisimple_normalized`
preserves regularity.
