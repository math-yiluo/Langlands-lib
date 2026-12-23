# Restricting the action to a perverse summand

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.2 (p. 126), the maps between consecutive perverse cohomology objects decompose by support. The following consequence isolates what is needed on an ordinary stalk row. The statement allows any family of perverse retracts satisfying the indicated commutation.

For each perverse index $n$ choose a retract $B_n$ of $P_n$. At $x$ take the ordinary degree $m$ stalk of each map and sum over $n$. This is `supportRowMap`, applied to the inclusions and projections to give maps $s$ and $p$. Suppose the full row has a scalar-compatible action of the exterior algebra of $V$, each generator takes column $n$ into column $n-1$, and $sp$ commutes with the generators.

`SupportRowRetractStatement` asserts that the row for $B$ then has a scalar-compatible action of the same exterior algebra with the same degree rule. Both $s$ and $p$ lift to exterior-linear maps whose composite $ps$ is the identity. The algebraic reason is that the generators and scalars generate the exterior algebra, so one can act by $a$ on the summand via $p a s$. This conclusion requires no freeness and leaves the geometric commutation hypothesis as an input.
