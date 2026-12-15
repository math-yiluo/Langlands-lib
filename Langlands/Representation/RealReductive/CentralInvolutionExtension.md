# Extension across a central involution

Let $H$ be an open subgroup of a topological group $G$, $σ$ a Hilbert
representation of $H$, $c$ a central element with $c^2=1$, and $a∈ℂ$
with $a^2=1$. Assume that if $c∈H$, its given action is multiplication by
$a$. Then `centralInvolutionExtension` is a Hilbert representation on the
same space for the subgroup $U=H\langle c\rangle$, extending $σ$ and acting
by $a$ at $c$. This construction applies to an identity component enlarged
by the coroot sign of a rank-one Cayley wall.

The construction follows from the two possible forms of an element of $U$.
Centrality gives a product of an element of $H$ and a power of $c$, and
parity reduces the power to $1$ or $c$. The auxiliary `involutionOperator`
uses $σ(g)$ on $H$, $aσ(gc)$ on the rest of $Hc$, and zero outside $U$.
Compatibility makes the formula $T(hc)=aσ(h)$ hold even if the two cosets
coincide. Checking the four products with these two forms and cancelling
$c^2$ and $a^2$ proves multiplicativity of `centralInvolutionAction`.

Joint continuity follows by pulling back along the open embedding
$(h,x)↦(gh,x)$ around each point $(g,x)$. There the action is the given
jointly continuous action followed by the fixed bounded operator at $g$.
`centralInvolutionAction_inner` proves preservation of unitarity since $a$
is $1$ or $-1$. `centralInvolutionAction_irreducible` proves preservation of
irreducibility because any closed invariant subspace is invariant under $H$.
