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

For an irreducible unitary restriction to \({}^0G\),
`exists_weylAlternatingExpansion_of_compactCartan_constituent` obtains
the central scalars from Schur's lemma and applies the component-sum
formula to recover the full Weyl expansion of the ambient character.
