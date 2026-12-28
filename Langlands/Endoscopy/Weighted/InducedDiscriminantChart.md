# Discriminants of induced root systems in common coordinates

For an induced datum $A$ with root subset $R$ containing the endoscopic
Levi roots $S$, `commonIndex` identifies the roots of its specified Levi
with $S$. This is the restriction of the root bijection of $A$. Using its
inverse and the character lattice identification gives `commonChart`,
a chart for that Levi valued in the same root datum as the original
endoscopic chart. The pairing condition follows by restriction of the
pairing identity for $A$. The actions match with identity Weyl element.

For a toral vector $Y$ in ambient coordinates, restriction along the
lattice equivalence gives the same point of the invariant quotient.
`commonChart_point` checks this on linear generators before taking
invariants. Thus `aeval_common` evaluates the induced discriminant in the
original generator coordinates as the root product of the restricted
vector.

`commonChart_dvd` shows that this polynomial divides the ambient
discriminant. Before passing to invariants, the two products are over the
image of the induced root indices and all ambient indices respectively.
When the first product is nonzero, cancellation shows that the quotient
is invariant. When it is zero, divisibility already forces the second
product to vanish. The generator isomorphism preserves divisibility.
Consequently the induced discriminant needs no additional zeros beyond
the ambient support.
