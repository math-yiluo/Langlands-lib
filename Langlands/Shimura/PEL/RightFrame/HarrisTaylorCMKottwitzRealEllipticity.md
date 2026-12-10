# The real spectral criterion for compact slice centralizers

`RegularRealSliceCompactnessStatement` concerns a regular real Harris
similitude \(\gamma\). Under the signature alternative that makes every
real multiplier positive, the centralizer on the slice \(|\nu|=1\) is
compact exactly when the roots in each complex matrix chart have squared
absolute value \(\nu(\gamma)\).

For the implication from compactness, the normalized point
\(\nu(\gamma)^{-1/2}\gamma\) belongs to its slice centralizer. The image of
that centralizer in each matrix chart is bounded, so the positive and
negative powers of the normalized point have bounded norms. A spectral
value of a matrix has absolute value bounded by its norm times the norm of
the identity. Spectral mapping for powers and inversion therefore gives
absolute value one for every eigenvalue of the normalized point. Scaling
back gives the required squared absolute value. The reverse implication
uses `isCompact_sliceCentralizer_of_isRegularElliptic`, which obtains
boundedness in a signature-orthonormal eigenbasis.

This is the matrix criterion for compactness of the centralizer modulo the
positive split centre in Kottwitz's real orbital formula
(Invent. Math. **108** (1992), Lemma 3.1, pp. 658–659). The compactness
criterion here follows from the real matrix charts and spectral bounds.
