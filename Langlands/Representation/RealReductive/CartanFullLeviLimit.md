# Restriction of a nondegenerate limit to the zero Levi

`transportZeroGroupRepresentation` pulls a Hilbert action back along the inverse of
`leviZeroGroupEquiv`. The norm-one group of the full Levi and the zero Levi use the same
linear realization and ambient dagger, so `isNondegenerateLimit_toUnitsEquiv` transports
nondegenerate limits along this equivalence.

The limit predicate modulo the split component supplies a nondegenerate limit on the norm-one
group. `isNondegenerateLimit_restrictToZeroLevi` transports this witness. The transported
Hilbert action is exactly the restriction to the zero Levi.
