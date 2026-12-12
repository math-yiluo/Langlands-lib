# Spherical coset functions with a central character

This module works with a group \(G\), a subgroup \(K\), a homomorphism
\(\zeta \colon C \to G\) with central image, and a character
\(\chi \colon C \to \mathbb C^\times\). It uses the spherical function conditions
in `KPSphericalHeckeTransferStatement`.

`sphericalCell K ζ x` is the set \(Kx\zeta(C)K\).
`sphericalCosetFunction_exists` constructs a function with value \(a\chi(c)^{-1}\)
at \(p x \zeta(c) q\) and value zero outside this cell. For two expressions for the
same element, comparing them puts \(x^{-1}k x\) in \(\zeta(C)K\) for some \(k\in K\).
The stabilizer hypothesis forces the character of the resulting central factor to
be \(1\), so the two prescriptions agree. The function is unique and belongs to
`sphericalHeckeSubmodule K ζ χ`, the submodule of spherical Hecke functions.

The basis lemmas apply to a family of distinct cells with nonzero prescribed values
at their representatives. Evaluating a finite linear combination at a representative
isolates its coefficient and proves linear independence. If the cells cover the
nonzero values of every spherical function, `sphericalCosetFunction_span` proves
that the family spans. A finite list of supporting cells for a function \(\phi\)
gives a finite set of basis indices. At index \(i\) the coefficient is
\(\phi(x_i)/a_i\), and the spherical transformation laws extend the identity
at the representatives to every point.

These are group-theoretic forms of the double-coset arguments in D. Kazhdan and
S. J. Patterson, *Towards a generalized Shimura correspondence*,
Advances in Mathematics 60 (1986), 161–234, §3, Theorem 3.3(i).
