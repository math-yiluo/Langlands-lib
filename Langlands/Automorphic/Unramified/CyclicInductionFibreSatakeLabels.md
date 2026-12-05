# Satake labels of induced Euler polynomials

Let \(p\) be an unramified finite place in the number field extension \(L/K\).
Suppose a rank \(r+1\) spectral system over \(L\) is defined at every place
\(w\) above \(p\). If its Euler denominator there is \(P_w(X)\) and the
residue degree is \(f_w\), the induced denominator is
\(\prod_{w\mid p}P_w(X^{f_w})\).

`SpectralSystem.CyclicInductionFibreSatakeLabelsStatement` gives an unordered
spectrum of rank \((r+1)[L:K]\) with that denominator and its spherical
Satake character at \(K_p\). Each factor has constant coefficient one and
degree \((r+1)f_w\). Since the ramification indices are one, the sum of the
residue degrees is \([L:K]\). The resulting polynomial comes from a multiset
of nonzero complex eigenvalues by `Eigenvalues.exists_eulerPolynomial_of_natDegree_eq`,
and `satakeCharacter` realizes the spherical character.

The polynomial is the one used to compare the unramified characters in
Henniart and Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean
Fields)* (1995), §8.10.
