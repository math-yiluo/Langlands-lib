# The local Weil map of a quadratic CM plane

`CM.AuxiliaryField.induced` is induction of the upper Hecke component
along the map of Weil groups associated to the embedding of completions.
It uses `extensionInduce` on the one-dimensional representation of
`upperCharacter`. The upper local field is packaged over the residue prime
of the base place. `upperRec` chooses geometric reciprocity by
`geometricWeilReciprocityExistenceUniqueness`, and `upperArtin` takes the
inverse in the unit group to match `ProductFiniteModel.artinHom`'s
arithmetic convention. The equality `towerPadicField_topology_eq` identifies
the canonical topology with the completion topology, hence `upperArtin`
and the composite `upperCharacter` are continuous at every finite place.

## Restriction and induction

Assume the base reciprocity satisfies the geometric relation. The norm
identity `reciprocityUnits_extensionWeilMap` survives inversion because
the local norm is multiplicative. Consequently `artin_completionWeilMap`
sends the upper Weil image into the norm subgroup in abelian coordinates.
At a nonsplit place the upper local degree is two. The range index
formula `extensionWeilMap_range_index` and `normWeil_index` give index two
on both sides of the resulting inclusion of subgroups of the base Weil
group. Thus `completionWeilMap_range` identifies them.

Given a `LocalPair` at a nonsplit place, both diagonal characters pull back
to `upperCharacter` by the norm formula for the pair. To prove
`LocalPair.extension_induction`, transport this character to the range by
the inverse of the injective Weil map. The pullback equalities prove that
the two distinct coordinates extend this character. `diagonalRep_induction`
now gives a linear isomorphism intertwining the diagonal action at every
Weil and Deligne argument with the induced action of the Weil argument.
This derives the nonsplit induction formula from the local pair data. It
does not assert global automorphic induction.
