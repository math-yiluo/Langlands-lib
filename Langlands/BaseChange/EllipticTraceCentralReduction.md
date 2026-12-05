# Central character reduction for elliptic traces

Scalar multiplication by a nonzero field element preserves regular
ellipticity in characteristic zero. The characteristic polynomial is
obtained by scaling its roots, so it remains irreducible and hence
separable. Left translation of a regular elliptic test by a central
matrix therefore preserves the support condition.

If the central matrix acts by a scalar, left translation multiplies
the integrated action and its trace by that scalar. Apply this to all
central translates of one elliptic test. The resulting identity is a
finite linear combination of multiplicative characters on the center.
Linear independence lets us take the coefficient of the reference
representation's central character, combining all the terms with that
character. This yields a trace identity on the original elliptic tests
involving only representations with exact central character agreement.

An essentially square-integrable representation has a unitary central
character after its real determinant twist. The modulus of the original
central character at a scalar uniformizer is \(q^{-ns}\), where \(q\)
is the residue field cardinality and \(s\) is the exponent removed by
the twist. Since \(q>1\) and \(n>0\), the surviving terms all have the
same exponent as the reference representation. Removing this common
exponent gives square-integrable representations with the same unitary
central character. Multiplying a test function by the real determinant
character gives the trace of the twisted action and preserves regular
elliptic support.

`ellipticDiscreteTraceSeparation_of_squareIntegrable` applies the
assumed `EllipticSquareIntegrableTraceSeparationInput` to this family.
It transports the resulting equivalence back by the inverse twist.
The input is finite trace separation for square-integrable
representations with a common unitary central character.

Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, §3, Theorem 3, proves the elliptic orthogonality
relation for these square-integrable representations. It appears on
printed pp. 110–111 (PDF pp. 121–122) of the Bowdoin proceedings
(*Harmonic Analysis on Reductive Groups*, Progress in Mathematics 101,
Birkhäuser, 1991). In the Library this relation is
`EllipticCharacterOrthogonalityStatement`, proved by
`ellipticCharacterOrthogonality`.
