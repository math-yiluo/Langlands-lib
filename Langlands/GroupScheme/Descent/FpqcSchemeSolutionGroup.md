# Group schemes from fpqc scheme solutions

The unit, inverse and multiplication constructed on affine charts give a
`GrpObj` structure on the underlying quotient scheme. For each group axiom,
faithful pullback reduces the equality to the corresponding identity between
sections of the supplied group. Projection identities for the cartesian monoidal
structure identify the two sides with the required unit, associativity or inverse
identity.

The pullback comparison is a group isomorphism. Its unit and product equations
follow from the local section formulas and the monoidal comparison maps for
pullback. Compatibility with the supplied Čech datum is checked using the
quotient pullback square. The two transports have the same structure map on
the overlap and the same composite with the quotient projection, by the
relation equation of the scheme solution and the canonical overlap formula.
`fpqcSolution` packages the quotient group and this compatible isomorphism.

This is the group-structure part of faithfully flat descent in Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, printed p. 156, using
the full faithfulness in §6.1 Theorem 6(a), printed pp. 135–136. The literature ID is
`bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
