# Vanishing of the semi-global endoscopic weighted character

`placeVanishing` proves `PlaceVanishingStatement` following the two cases in the
lemma of Mœglin–Waldspurger X.4.7, p. 1199. It uses `placeCharacter`, the proof
of `PlaceCharacterStatement` in `PlaceCharacterProof`, and `nonrelevantDescent`,
the proof of `NonrelevantDescentStatement` in `NonrelevantDescentProof`.

For a relevant global bottom datum, `LocalCharacter.cancel` first treats the
chosen place. The sum over its finite support is zero if the support is empty.
Otherwise use a member to extend the tests, apply `nonrelevantDescent` to the
elliptic blocks in `NonrelevantInduction`, and identify the two sums by
indexing over the support with its membership proofs. On that support `choose`
returns its argument. By `placeCharacter` each product in the splitting has this
zero factor for every height. Integrating and summing gives zero.

For the globally nonrelevant case, `AuxiliaryCharacter.integrate` moves both
finite sums and their constant coefficients inside the integral, using the given
integrability of each term. At almost every height `AuxiliaryCharacter.identify`
restricts the sum in `RegularExpansion.value` to the image of the fixed lifts.
The second embedding in `Realizes` matches upper families with splitting terms,
with zero terms outside the image. Evaluation of each pure tensor gives the
product of induced entries. The regular part of the assumed
`AuxiliaryDescentStatement` then annihilates this integrand by the transfer
comparisons for the same expansion. Almost everywhere equality suffices for the
integral to vanish.
