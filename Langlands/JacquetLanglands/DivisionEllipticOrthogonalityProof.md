# Elliptic orthogonality on the division central quotient

`divisionEllipticOrthogonality` proves `DivisionEllipticOrthogonalityStatement.{u, uV}`
with both universe parameters free. For two irreducible square-integrable
representations of `GL_n(F)` with the same unitary central character, the product
of their transported characters, with complex conjugation on the second, descends
to `Dˣ / Z(Dˣ)` and vanishes on the nonregular locus. It is integrable for any
Haar measure on the quotient. Its integral is the total Haar mass if the
representations are equivalent and zero otherwise.

The proof applies `divisionEllipticOrthogonality_of_splitCoefficients` to
`BaseChange.ellipticOrbitalCoefficient` and `BaseChange.ellipticCoefficientTrace`.
The reduction uses the two coefficient formulas in the split elliptic Weyl
pairing, where they give the value one for equivalent representations and zero
otherwise. Scalar covariance and unitarity give the descent of the transported
product to the division quotient. The matched elliptic measure identity
`integrable_integral_of_matchingElliptic` transfers integrability and multiplies
the split pairing by the total Haar mass of the division quotient.

The split pairing is Clozel's Theorem 3 in *Invariant harmonic analysis on the
Schwartz space of a reductive p-adic group* (1991), printed pp. 110–111.
Badulescu compares the split and division pairings in *Correspondance de
Jacquet–Langlands pour les corps locaux de caractéristique non nulle* (2002),
§6, printed pp. 745–746.
