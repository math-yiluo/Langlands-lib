# The compact Cartan formula for restricted parameters

`HasRestrictedCompactCartanCharacterFormula` is the compact Cartan character
formula on the identity component of the norm-one group, at the restrictions of
an ambient form and an ambient positive system. The restrictions use
`zeroCartanIdentityComponentRestriction`.

The compact Cartan can be realized by mapping along the forward Lie equivalence
to the identity component or by taking the inverse image under its inverse.
`identityComponentCartan_eq_identityComponentCartanSubalgebra` identifies the
two subalgebras by membership, and both restriction maps evaluate a form on the
same underlying ambient vector. After transporting the formula along this
identification, `hasPrescribedIdentityComponentCartanNumerator_of_restrictedFormula`
applies the local ρ-cover numerator formula for the given genuine differential.
