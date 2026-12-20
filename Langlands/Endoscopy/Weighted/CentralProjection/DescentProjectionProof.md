# Proof of the two projections after (21)

`descentProjection` first uses \(e\ge1\) to deduce the rank inequality
from \(p>Ne+1\). `descent_rank_bounds` gives all three rank bounds
for the tori in the diagram.

By `descentValuation`, the central differential of the intermediate
group and precomposition with `fixedPull` are bijective. Between
them is precomposition with `eG`, inverted by precomposition with
its inverse. Composing gives the bijectivity of `descentMap`, hence
the unique solution for the specified input.

For any such solution the splitting of its image under the central
differential holds by definition. The derivative condition on `x`
implies positivity after precomposition with `eT`. Apply the chain
part of `descentValuation` for the intermediate and transported
arguments. Apply `projectedUnit` to the same equation and splitting
to obtain the unit criteria for the two ambient data of p. 172.
Finally use `stableProjection_of_unit` twice, with the two rank
bounds already proved. This applies the stable recursion to the
two different sets of induced pairs, each with its own fixed dual
action.
