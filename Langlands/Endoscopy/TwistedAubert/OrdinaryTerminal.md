# Ordinary maps on matrix cut quotients

For a finite length smooth representation $A$ of $\mathrm{GL}_n(E)$ write $C^k(A)$
for the degree indexed by sets of $k$ cuts. The object `terminalObject` at $k>0$
is the cokernel of the differential from degree $k-1$. It is $C^0(A)$ at $k=0$.
This construction is useful for the ordinary representation underlying the
signed comparison in AGIKMS, Proposition 4.5.2 (printed pp. 94–95). The lemmas
here are direct consequences of the matrix cut definitions. They work for every
$k$ without requiring vanishing in higher degrees or a twist on $A$.

Given an intertwiner $f$, `termMap` applies its normalized Jacquet map to
the values of an induced function. Refining a cut set commutes with this
operation, as seen on representatives of the Jacquet quotient. Applying the
maps to every component gives `degreeMap`. The commutative squares imply
`degreeMap_d` by the signed differential formula. Evaluating on functions and
then on Jacquet representatives proves the composition, identity and zero laws.

`terminalProjection` is the identity in degree zero and the cokernel map in
positive degree. `terminalMap` uses the degree map directly at zero. In positive
degree `degreeMap_d` shows that it descends through the incoming range, and
checking equivariance on representatives gives an intertwiner. The formula
`terminalMap_projection` and surjectivity of the projection then give
`terminalMap_comp`, `terminalMap_id` and `terminalMap_zero`. In particular,
applying the terminal construction to a retraction preserves its defining
identity.
