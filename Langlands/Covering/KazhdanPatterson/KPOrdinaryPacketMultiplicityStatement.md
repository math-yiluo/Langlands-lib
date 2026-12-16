# Multiplicity in an ordinary rank-two fibre

`KPOrdinaryPacketMultiplicityStatement` assumes `KPRankTwoLocalResidualStatement`. Thus for a noncuspidal irreducible ordinary summand the local commutators must act trivially outside a finite set that may depend on the summand.

Fix a finite set of finite places and a set of irreducible subspaces of the canonical rank-two automorphic Hilbert space. Index its outside spherical subspaces by their actual inclusions. For each of these, assume an outside eigenvalue pair family with the stated spherical Hecke action and attached isobaric parameters, as in `KPOrdinaryDiscreteExpansionStatement`.

For any reference family of pairs, at most one such subspace matches all its outside traces and determinants. If an index matches, the sum over the matching fibre of the discrete compression weights of any bounded operator equals the weight at that index.

This internal reduction combines the cuspidal alternative in `KPOrdinaryPacketSupportStatement` with scalar multiplicity for the residual alternative. It makes no assertion that a given fibre is nonempty.
