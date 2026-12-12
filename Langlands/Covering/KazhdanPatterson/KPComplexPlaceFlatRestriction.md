# Restriction of an adelic flat family to a split complex place

Suppose the cover coefficients are killed by \(n\), and fix a continuous
homomorphic lift of insertion at a complex place.
Every complex diagonal has an \(n\)-th root, so its lift lies in the
power-center subgroup. The continuous inducing character on this
subgroup restricts to a product of complex quasicharacters in the
diagonal coordinates. Write their weights as \(k_i\) and their
exponents with respect to the normalized complex absolute value as
\(e_i\).

`kpComplexPlaceFlatRestriction` identifies the corresponding
restriction of a smooth adelic flat family with a flat family of
complex principal-series sections. At parameter \(z\) it uses the
adelic parameter \(z-e\). Its value on the complex group is the
restriction along the place lift, with a fixed right argument
whose component at that place is the identity. Dividing by the
Iwasawa height character at that argument makes the restriction to
the unitary group independent of \(z\).

The proof uses the archimedean slice at the product of the lifted
local argument and the fixed right argument. The local lift commutes
with the right argument near the identity. Their projections commute,
so conjugation gives two lifts with the same projection, and these
agree near the identity by the local power map and the central kernel
of exponent dividing \(n\). Uniqueness of the upper unitriangular lift
transfers the inducing invariance. The squared complex norm is the
adelic norm of the inserted idele, so the half modulus and the height
twist give the principal-series character at \(z\).
The diagonal computation is `kpComplexPlaceDiagonalTwistedWeight`,
which applies to any character with the stated complex diagonal
parameters and shifts its exponents by the twist.

The local principal-series flat functions and their standard integral
appear in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§§I.2 and I.6. Section II.1 uses such local factors for adelic
sections.
