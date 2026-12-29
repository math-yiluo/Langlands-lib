# Grading the infinitesimal Whittaker equations

`JacquetGradingExistence` asserts that a `GenericCell` with character
\(\chi\) has a `JacquetGrading` \(d\). For every \(Z\) in the nilradical
of the minimal parabolic \(B\), the vector \(\operatorname{Ad}(w)Z\)
lies in the real span of the \(d.X_i\), where \(w\) is the cell's long
representative. For \(n=w\exp(Z)w^{-1}\) in the character subgroup,
\[
  \chi(n)=\exp\bigl(d.\psi(\operatorname{Ad}(w)Z)\bigr).
\]

This is the Lie algebra input to `JacquetMomentGeneration`. Its origin
is the simple-root height grading of a minimal parabolic. The real
frequency of the character pulled back by conjugation kills nilradical
brackets and is nonzero on each simple root space. The principal bracket
pairing then gives complementary partners for the positive degrees.
Ordering those degrees gives the triangular pairing required by
`JacquetGrading`. Conjugation transports the grading to the group on
which the original character is defined.
