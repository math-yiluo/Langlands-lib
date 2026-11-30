# Heisenberg representations and beta-extensions over a common character

`extensions_of_characterPair_eq` transfers the Heisenberg representation
on `J¹` and its beta-extension on `J` through the identity on underlying
group elements, using the equalities of the two subgroups. Equality of
the character pairs identifies the pullback character with the target
character. `IsHeisenbergRepresentation.conj` then gives the Heisenberg
property on the target. The uniqueness clause of `heisenbergRepresentation`
also identifies the equivalence class of this transported representation.

The beta-extension keeps finite dimensionality and smoothness. The
restriction equivalence pulls back along the identity subgroup
identification. For the intertwining condition, an element of the target
centralizer intertwines the common Heisenberg representation by
`heisenbergRepresentation`. The source intertwining formula writes it
as a product of a source centralizer element between two `J¹` elements.
The source beta-extension intertwines the central element, and
intertwining is preserved by multiplying on either side by elements
of `J`.

This implements the Heisenberg and beta-extension steps in
the proof of Bushnell–Kutzko (1994), (3.4), printed p. 124 (volume PDF
p. 137). The Heisenberg intertwining formula is in Bushnell–Kutzko
(1993), (5.1.1), printed p. 158 (PDF p. 170). The beta-extension
definition (5.2.1) is on printed p. 166 (PDF p. 178). The remark
that follows it compares extensions through the same double-coset identity.
