# Proof of agreement of character topologies

`fullPlaceTopology` proves `FullPlaceTopologyStatement`. The topology
on $T$ is induced by the homomorphism sending a point to its character
values in the upper completion, indexed by all integral forms on $D$.
By `isTopologicalAddGroup_induced`, addition and negation are continuous
because they are continuous in the product of unit groups. Each character
is continuous by projection. These arguments work even if the characters
do not separate points of $T$.

Consider a compatible square at two places. Composing the embeddings of
the $p$-adic base through the lower fields shows that the upper field
isomorphism respects the two tower structures over $\mathbb Q_p$.
`FiniteExtension.tower_isModuleTopology` identifies the actual topologies
as module topologies. After identifying the two residue primes,
`continuous_both` applies continuity of linear maps to this algebra
isomorphism and its inverse. The maps on units are therefore continuous.
By `pair_contract`, a character equals contraction followed by the local
unit identification. The matching identity for that identification
transports each character by the same unit isomorphism. In each direction
the identity on $T$ is continuous for the two induced topologies, giving
equality.

To check continuity of the pure tensor norm, it suffices to compose with
each character. The decomposition homomorphism is bijective by the unique
place hypothesis. The first part of `regularNormTensor` expresses the
composite as a product of integral powers of local conjugates. Here the
punctured neighbourhood condition at zero for the lower field follows by
mapping the punctured filter of $\mathbb Q_p$ into it. Each conjugation
fixes the lower field and hence the $p$-adic base. The same module topology
argument makes it continuous, and continuity of powers and finite products
concludes the proof.
