# A representative on the local Weil subgroup

The GL comparison in AGIKMS §5.4 uses the tempered parameter before swapping the two special linear factors. `StarFieldModels.parameterRep` takes the representative witnessing the group conditions at a key and transports it along the Weil isomorphism of the field models.

`parameterRep_class` identifies its class with the parameter of the block models. Temperedness at the key may be witnessed by a different representative. Conjugacy carries triviality on the second special linear group to the chosen representative, and transport fixes this factor. This proves `parameterRep_tempered`.

For positive standard degree, `parameterRep_parity` proves parity with the block sign, assuming the packet extension and the field lift agree on whether the extension is trivial. In the untwisted case this follows by pullback. For a unitary group, agreement on the subgroup and surjectivity show that the chosen element outside the kernel maps outside the local subgroup. Its image gives a lift whose conjugation and square agree under transport. Pullback gives parity for this lift. Every other lift is a translate by an element of the subgroup, so `parityChangeLift` gives the same parity for the specified lift.
