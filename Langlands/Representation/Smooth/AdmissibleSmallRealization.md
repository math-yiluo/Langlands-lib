# Small realizations of admissible smooth representations

`exists_admissible_smoothRep_equiv_of_firstCountable` applies to a complex admissible representation of a first-countable nonarchimedean group. It gives an equivalent admissible smooth representation in an independently prescribed carrier universe.

A countable neighborhood basis at the identity yields a cofinal sequence of open subgroups. Smoothness places each vector in the fixed space of one of these subgroups. Admissibility makes each fixed space finite dimensional. The union of the images of their finite bases is a countable spanning set of the entire representation. A basis chosen from this spanning set can be reindexed in the prescribed universe, and `transportRepresentationEquiv` transports the action and admissibility along the resulting coordinate equivalence.

The argument is an elementary consequence of the smoothness and admissibility definitions. It uses the same basis reindexing as `Langlands.Representation.Smooth.SmallRealizationProof`, where the spanning set is an orbit of a vector in an irreducible representation.
