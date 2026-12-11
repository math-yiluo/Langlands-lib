# Weyl expansion from a compact Cartan formula

`identityComponentCartanNumerator` multiplies the Weyl denominator by a
constituent character pulled back to the \(\rho\)-cover above
\(B\cap({}^0G)^0\).

`regularCharacterFunction_innerConj_eq` shows that regular characters
are invariant under inverse conjugation. Conjugation gives a second
regular character function for the same representation. Uniqueness of
the trace gives almost-everywhere equality, and continuity on the open
regular set gives equality there.

`exists_identityComponentCartanAlternant_of_regularCharacter` applies
the compact Cartan formula to obtain the subgroup alternant over \(B^0\).
Translation by a central lift preserves the Weyl denominator. The
constituent character transforms by the scalar of that central
element, so the central extension theorem gives the subgroup alternant
on the whole restricted cover.

`exists_weylAlternatingExpansion_of_compactCartan_character_sum` uses
the ambient central action both to form the subgroup alternant and to
transfer it to the full \(\rho\)-cover. The transfer uses the comparison
of a conjugate sum of the constituent character with the ambient character.
For an irreducible unitary restriction to \({}^0G\),
`exists_weylAlternatingExpansion_of_compactCartan_constituent` obtains
the central action from Schur's lemma and the comparison from the
orthogonal projection trace formula.

`exists_weylAlternatingExpansion_of_compactCartan_internalSum` assumes a
finite internal sum of closed invariant subspaces on the identity
component, with a compact Cartan formula for each summand. The scalar
commutant gives the central action and ensures that a coordinate
projection yields a nonzero scalar in the conjugate trace sum. The
pointwise character comparison for that projection supplies the
character sum required by the transfer.
