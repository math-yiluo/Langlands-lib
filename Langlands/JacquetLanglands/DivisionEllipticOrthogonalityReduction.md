# Division elliptic orthogonality from the split coefficient formulas

For a nonarchimedean local field of characteristic zero, the extended
elliptic character on the division units reads the split character at a
regular correspondent and is zero at a nonregular point. Character values
agree for all choices of correspondent. The extension is conjugation
invariant, satisfies the scalar covariance of the split character, and
is continuous on the regular division locus with the module topology.

The theorem `divisionEllipticOrthogonality_of_splitCoefficients` derives
`DivisionEllipticOrthogonalityStatement` with its two universe parameters
free from the split elliptic orbital-coefficient and trace-coefficient
formulas. On the split side, the ordinary Weyl measure decomposition on
a determinant window supplies the specified normalized torus measure
for `ellipticCharacterProduct_orthogonality_of_weyl`. It makes the split
elliptic pairing one for equivalent representations and zero otherwise.

On the division side, each central unit is the image of a scalar unit
of the base field. Transport the shared unitary central character along
this identification. The product of the two extended characters, with
complex conjugation on the second, descends to the central quotient.
Its restriction to the open regular locus is continuous in the quotient
coordinates, so its zero extension is Borel. It agrees with the split
character product at corresponding regular points. The matched elliptic
measure identity gives integrability and scales the split integral by
the total division quotient Haar mass, as required.

## Source

Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), Theorem 3, printed pp. 110–111, proves the split
elliptic orthogonality relation. Badulescu, *Correspondance de Jacquet–Langlands
pour les corps locaux de caractéristique non nulle* (2002), §6, printed
pp. 745–746, compares the normalized elliptic pairing on matched tori
and identifies the compact central quotient pairing.
