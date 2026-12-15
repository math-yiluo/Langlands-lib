# The prescribed packet in the tame expansion

Let $Y$ be a genuine discrete rank-two summand for twist zero. Outside the
chosen finite set all places must be tame and $Y$ must have nonzero fixed
vectors for the chosen lifts of the integral groups. Fix local Haar measures.

`KPTamePacketExpansionStatement` asks for a system of pairs on subspaces,
Hermitian on $Y$. For any central character take the packet of genuine
discrete summands with that character sharing an irreducible admissible
isotypic model with $Y$ at each outside place. Any orthogonal family $A$
inside this packet spanning it in the sense of closed linear span extends
to an orthogonal decomposition $B$ of the entire discrete part with the
following properties.

For every trace-class operator with discrete genuine range in that central
eigenspace and fixed by all outside levels, the scaled traces with tame
word insertions satisfy `KPDiscreteWordSum` for the diagonal weights in $B$.
On the support of these weights, the members of $A$ are exactly the terms
with the same outside traces and determinants as $Y$. This formulation
retains the full family $A$ even when some diagonal weights vanish.

This internal statement combines `KPTamePairExpansionStatement` with the
local criterion `KPTameCommonPairStatement`. Orthogonality and the closed
span hypothesis identify the matching terms in the extended family. There
is no assumption of multiplicity one or cuspidality.
