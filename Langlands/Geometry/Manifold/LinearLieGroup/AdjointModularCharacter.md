# Modular character in exponential coordinates

Let \(G\) be a real linear group, a subgroup of the units of a
finite-dimensional complete normed real algebra \(A\), with an exponential
Lie algebra \(\mathfrak g\subseteq A\). For \(g\in G\), `absDetAdjoint`
is \(|\det \operatorname{Ad}(g)|\), the absolute value of the real
determinant of conjugation \(X\mapsto gXg^{-1}\) on \(\mathfrak g\).

`modularCharacter_eq_absDetAdjoint` shows that Mathlib's modular
character of \(G\) (with the local compactness supplied by the exponential
chart) equals `absDetAdjoint`. The modular character is the Haar modulus
of inner conjugation by \(g\). Conjugation takes the exponential box for a
basis of \(\mathfrak g\) to the exponential box for the image basis under
\(\operatorname{Ad}(g)\), so the Haar mass of the second box is the mass of the
first scaled by the modular character. The positive limits of the two
masses divided by the coordinate box volume differ by the absolute
determinant of the basis change, which is \(|\det\operatorname{Ad}(g)|\).
Comparing those limits identifies the scale, so with the convention of
Mathlib's `modularCharacter` the formula reads
\(\Delta_G(g)=|\det\operatorname{Ad}(g)|\).
