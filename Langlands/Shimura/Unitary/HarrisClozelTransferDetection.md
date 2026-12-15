# Detecting the transferred summand

`HasFiniteTransferAtPair` collects the finite transfer conditions for a summand `T` and a cuspidal presentation `P`. At each finite CM place it asks for an irreducible admissible constituent with an injective intertwiner into the restriction of `T`. It requires division transfer at `w` and its conjugate, and split transfer everywhere else.

## Origin and proofs

These are the finite transfer hypotheses of `ClozelUnitaryDescentSupercuspidalStatement`. The following consequences use the witnesses themselves.

* `twoPlace` assumes splitting of the extension below `w`, division above that place, and an infinite splitting chart. The two places are distinct by `ne_conjPlace_of_isSplitPlace`. Every other splitting chart is part of `IsSplitLocalTransfer`.
* `supercuspidal` uses `isSupercuspidal_completionRepresentation` at `w` and the given division transfer there to exhibit a supercuspidal division summand. It makes no supercuspidality assumption on the conjugate factor.
* `exists_family` assumes the summand is a unique closed copy and involution stable. `divisionRealBaseSummand_occursAt` turns the local embeddings into occurrences in the regrouped action. At each finite place, `nonempty_detectingPair` gives local existence using quasi-splitness and twisted trace nonvanishing in the nonsplit case. At the division place `exists_detectingPair_selection` gives a prescribed first entry. An auxiliary place above a different real-subfield place avoids both division places, so `AuxiliaryRegularPlace.exists_regularAt` applies by split transfer. `DetectingFamily.exists_prescribed` imposes both choices on the same family.
