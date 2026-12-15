# Infinitesimal characters in the two complex coordinates

`orientedComplexRep P b` uses the given complex action for `false` and
its conjugate pullback for `true`. The map `orientedComplexEquiv` identifies
the underlying Hilbert spaces isometrically, and `orientedComplexEquiv_action`
records the argument at which the original action is evaluated.

## Origin and proof

`conjugatedComplexRep_character` transports a given infinitesimal character
when the reversed pair of weights is a regular base-change weight.
The identification of compact-finite spaces intertwines the new Lie action
with the old one precomposed by `complexFlip`. This extends to the enveloping
algebra by `envelopingAction_intertwine`. Restricting to each central block
using `lift_centralElement` and `complexFlip_blockHom` gives the scalar from
the opposite block. The witness from `exists_highestWeight_witness` and
`hasInfinitesimalCharacterOfWeight_of_block` give the full character.

Given a Lie-equivariant injection of the compact-finite vectors into a
regular, conjugate self-dual cuspidal realization, `orientedComplexRep_character`
first applies `complexPlaceWeight_infinitesimalCharacter` in the original
coordinate. The block exchange handles the conjugate coordinate.
`complexPlaceWeight_baseChange` identifies the ordered weights in each case.

For any signature matrix and strictly decreasing coefficient weight,
`exists_complexTwist_trace` uses `regularUnitary_twist` to obtain a unitary
intertwiner. Irreducibility gives a nonzero vector, so the intertwiner is
nonzero. The hypothesis `HasTwistedTracesOfWeight` then gives a nonzero
twisted trace for the matching infinitesimal character.
