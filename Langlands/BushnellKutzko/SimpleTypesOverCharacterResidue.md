# Relative periods and residue scalars of a common simple character

The character and defining sequence of the second stratum can be
presented on the first lattice chain by equality of the orders. For
strata of the same level this lets `simpleCharacterInvariants` identify
the ramification indices. The relative period times the ramification
index equals the base period by
`LatticeChain.subfieldChain_period_mul_ramification`, which computes
both products using the shift of a uniformizer. The two relative
periods thus agree.

`CentralizerResidue.sup_eq_of_pair_eq` identifies the centralizer
orders modulo the first endomorphism filtration using the common
character and `simpleCharacterIntertwining`. Its consequence for the
field orders lets `LatticeChain.exists_residueEquiv_of_fieldOrder_sup_eq`
compare the residue scalars acting on layer zero. For each scalar, its
integral lift agrees with an element of the other field order modulo
the first endomorphism filtration. The two images in the additive
endomorphism ring of the layer coincide. Both scalar actions are
faithful because the layer is nonzero, so their common image induces
a field isomorphism. `commonCharacter_relativePeriod_and_residueEquiv`
returns this isomorphism with its equality of scalar actions on layer
zero, together with the relative period equality.

This derives the layer comparison needed in Bushnell–Kutzko (1994),
(3.4), from the common-character invariants and intertwining of
Bushnell–Kutzko (1993), §3.3.
