# Arthur's action on a product of two Arthur rows

`mixedPairArthur` proves [`MixedPairArthurStatement`](MixedPairInputs.md), the
two-block case of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, Theorem 1.9.1. Let $\iota:R\cong P\times Q$ be the given
isomorphism of an Arthur row with the product at exponents $(0,0)$. The twisted
normalized operator for the transposition, with the actions on $P$ and $Q$ and
the normalizing factors of those same blocks, exists. Every such value $U$ satisfies
$$
U(\iota x)=\iota(R.\mathrm{action}\,x).
$$

The proof applies [`mixedPairArthur_of_strings`](MixedPairArthurReduction.md)
to [`MixedOperators.mixedPairStrings`](MixedPairStringsProof.md). The latter
realizes $P$ and $Q$ as unitary quotients of two rows of centered discrete-series
strings using their given parameters. For these rows the transposition cancels
the reversal of the two blocks. The reduction therefore applies
[`twistedValue_eq_arthur`](MixedPairCore.md) with the block equivalences induced
by the actions on $P$ and $Q$. It transports the twisted value from the row
quotients to the given model and uses Arthur's normalized descent to identify
its action through $\iota$.
