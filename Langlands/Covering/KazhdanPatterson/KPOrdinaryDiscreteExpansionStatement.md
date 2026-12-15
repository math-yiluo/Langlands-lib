# Full ordinary discrete expansion for outside words

`KPOrdinaryDiscreteExpansionStatement` considers any orthogonal irreducible
decomposition of the discrete spectrum on the canonical rank-two linear
quotient. Keep those summands admitting spherical vectors separately at each
finite place outside a fixed finite set. For each, choose pairs giving its
outside Hecke characters, with isobaric data having those Euler polynomials
almost everywhere. The choice is independent of the operator.

For an operator with outside fixed range and trace-class discrete compression,
the traces of the discrete compressions with mixed words inserted on the left
are `KPDiscreteWordSum` for the diagonal compression traces. In particular the
sums converge unconditionally. There is no assertion of uniqueness of a
summand with given isobaric data.

This internal variant of `KPRankTwoOrdinaryMomentsStatement` keeps the whole
outside spherical part of the decomposition on equal footing. Its origin is
the spectral calculation in `KPRankTwoOrdinaryAction` and the distinction
between cuspidal and residual Hecke characters in `KPRankTwoOrdinarySupport`.
