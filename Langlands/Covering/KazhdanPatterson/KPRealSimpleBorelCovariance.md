# Borel covariance of the real simple-reflection integral

Let \(W\) be a central extension of the real general linear group whose
kernel is killed by \(n>0\). The canonical lift \(l\) of the upper
unitriangular group is defined by the bijective \(n\)-th power map. Let
\(w\) lie over a monomial representative of an adjacent transposition, and
let \(b\) lie over the diagonal with entries \(a_i\). A homomorphism
\(\iota:W\to E\) allows the integral to act on a function on a larger group.

`kpRealSimpleBorelCovariance` assumes that \(f\) is left invariant by
\(\iota(l(U))\) and that \(\iota(wbw^{-1})\) acts on \(f\) by the scalar
\(B\). Left multiplication of the evaluation point by
\(\iota(b l(u))\) multiplies the integral by
\(B|a_i^{-1}a_j|^{-1}\). The diagonal conjugation rescales the adjacent
transvection parameter by \(a_i^{-1}a_j\). The upper unipotent adds its
\((i,j)\) entry to that parameter. The remaining matrix has zero
\((i,j)\) entry, so conjugation by the monomial representative keeps it
upper unipotent. The canonical splitting respects both conjugations.
The real affine change of variables then gives the identity of
Lebesgue integrals.

This is the rank-one change of variables underlying the transformation law
of intertwining integrals in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§§I.2 and I.6.
