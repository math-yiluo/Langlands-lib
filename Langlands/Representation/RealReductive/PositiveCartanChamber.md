# Closed positive chamber in the Cartan decomposition

For Iwasawa coordinates \(d\) and a finite family \((\alpha_i)\) of linear
forms on the split subspace, `PositiveCartanChamberStatement` asserts that
every \(g\in{}^{0}G\) can be written \(g=k_1\exp(H)k_2\) with \(k_1,k_2\in K\)
and \(H\) in the split subspace. The exponent belongs to the Lie algebra of
\({}^{0}G\) and satisfies \(\alpha_i(H)\ge 0\) for every \(i\).
The theorem `positiveCartanChamber` proves this when \((\alpha_i)\) gives the
eigenvalues of the split adjoint action on a basis of the positive
nilpotent space and \(\alpha_i(d.\mathrm{direction})>0\) for every \(i\).

The proof starts with the polar decomposition `cartanDecomposition`.
It maximizes the involution trace pairing of the compact adjoint orbit of
the polar exponent \(X\) with the regular direction \(D\). At a maximizing
point \(T\), the derivative in the direction of the skew element \([T,D]\)
is minus its squared length for the positive trace form. Hence \([T,D]=0\).
Regularity and maximal abelianness put \(T\) in the split subspace.

For a joint root vector \(Y\) with eigenvalues \(a\) at \(T\) and \(b>0\)
at \(D\), the second derivative in the compact direction \(Y-Y^\dagger\)
is \(-ab\) times the squared length of \(Y+Y^\dagger\). The latter vector is
nonzero, since \(Y\) and \(Y^\dagger\) have distinct eigenvalues at \(D\).
The second derivative is nonpositive at the maximum, so \(a\ge 0\).
The compact factors lie in \({}^{0}G\). Conjugation of the polar exponential
then gives the required factorization and membership of the exponent in
the Lie algebra of \({}^{0}G\).
