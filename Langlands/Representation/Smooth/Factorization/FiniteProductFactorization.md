# Factorization over finite products of local groups

`finiteProductFactorization` factors an irreducible admissible complex
representation of a nonempty finite product of locally profinite groups.
It supplies an enumeration of the original factors, an irreducible admissible
representation at each, and an intertwining equivalence to their external
tensor product after reindexing the group.

This is the finite iteration of the two-factor factorization in
`TwoFactorExistenceProof`. For one factor, evaluation gives the equivalence.
For each successor, split the head factor from the remaining product by the
continuous group equivalence. Factor the representation into those two parts,
apply induction to the second part, and use the head–tail tensor equivalence.
Reindexing along the finite enumeration transports admissibility and
irreducibility.
