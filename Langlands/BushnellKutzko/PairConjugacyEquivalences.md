# Conjugacy of subgroup–representation pairs in group coordinates

`areConjugatePairs_iff_intertwining_equiv` unpacks `AreConjugatePairs`. A conjugator gives a subgroup isomorphism, and the transported representation equivalence intertwines along this isomorphism. Conversely, an indicated subgroup isomorphism given by conjugation identifies its target with the conjugated subgroup and transports the intertwiner to the common group.

The pointwise description gives symmetry and transitivity by inverting and composing the subgroup and representation equivalences. The identity conjugator gives the result for isomorphic pairs. Restricting the standard matrix-to-linear isomorphism to each subgroup transfers conjugacy from linear automorphisms to matrices. These formal consequences of `PairConjugation` implement the change of coordinates used in the BK94 (3.7)–(3.8) fiber argument.
