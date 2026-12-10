# Determinant of a real endomorphism commuting with a map without real eigenvalues

`Langlands.det_pos_of_commute_no_real_eigenvalue` proves that an invertible
real endomorphism \(U\) has positive determinant if it commutes with an
endomorphism \(J\) without real eigenvalues.

The proof studies \(U+xI+yJ\) for real \(x,y\). If its determinant is zero,
the complexified kernel is nonzero and \(J\) preserves it. A \(J\)-eigenvector
there is also a \(U\)-eigenvector, with eigenvalues \(a\) for \(J\) and
\(b=-x-ya\) for \(U\). A real eigenvalue of the complexification of \(J\)
would give a real eigenvector by taking real or imaginary parts. Thus
\(\operatorname{Im}a\ne 0\), and \((a,b)\) determines \((x,y)\). The two
eigenvalue sets are finite, so the determinant vanishes at only finitely
many points of the plane.

The complement of these points is path connected. The determinant is
positive for \(y=0\) and sufficiently large positive \(x\), by scaling to
the identity plus a small multiple of \(U\). Continuity then gives
positivity at the origin.
