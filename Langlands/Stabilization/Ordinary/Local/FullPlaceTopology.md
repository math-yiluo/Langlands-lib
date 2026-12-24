# Topology on the common group of local points

In the argument for Lemma 8.1 in Arthur, *A stable trace formula III*,
§8, pp. 118–124, the local tori at the distinguished places are compared
in common coordinates. `FullPlaceTopologyStatement` supplies the topology
for this comparison in the invariant tensor description. The definition
is motivated by splitting a torus and using all its characters as
coordinates over the splitting field.

Let $M$ describe the local multiplicative group in common coordinates,
let $D$ be an integral representation, and fix an additive identification
$t:(M\otimes D)^G\simeq T$. At a full decomposition place $P$, each
integral form on $D$ gives a homomorphism from $T$ to the multiplicative
group of the completion of the upper field at $P$. `characterTopology` is
the topology induced by the product of these maps over **all** integral
forms. The additive notation for $T$ corresponds to multiplication of
points.

This makes $T$ a topological group. All the character maps are continuous,
as is the norm of a varying local unit tensored with any fixed vector of
$D$. If `P.Matches Q` holds, the two induced topologies on $T$ agree.
The matching condition includes a commuting square of isomorphisms of
local fields over the same $p$-adic base and compatibility with the
chosen descriptions of the two multiplicative groups. These conditions
make corresponding character values differ only by a homeomorphism of
unit groups. No assertion of separation for arbitrary $D$ is needed.
