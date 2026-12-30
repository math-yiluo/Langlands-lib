# Changing Fourier data for a nonstandard triple

`nonstandardChange` proves
[`NonstandardChangeStatement`](NonstandardChange.md) without additional hypotheses.
It applies [`NonstandardChangeComparison.nonstandardChange_of`](NonstandardChangeComparison.md)
to the single-group formulas [`weilRootChange`](WeilRootChangeProof.md)
and [`kernelChange`](ChangeProof.md), both at universe zero
as in the field and algebraic closure of the statement.

Fix a triple and two compatible pairs of kernels $(P,Q)$ and $(P',Q')$.
For any one corresponding pair $(z,w)$, the two compatibilities give the same
identification of Cartans. It intertwines the changes of Fourier phase.
Thus the Cartan indices match across the groups before the change and again
after it. On corresponding roots the same nonzero multiplier occurs in the
old and new root values. It cancels in their ratio, so the products of norm
signs over symmetric Galois orbits agree. Cancelling the common nonzero old
Cartan index gives
$$
\gamma(P')\gamma(Q)=\gamma(P)\gamma(Q').
$$
This argument in [`gamma_change`](NonstandardChangeGamma.md) uses neither
pointwise comparison.

For the implication from the comparison for $(P,Q)$ to that for $(P',Q')$,
the existence of rational orbit presentations carries over at each eligible
toral parameter. To prove the identity for **arbitrary** such presentations,
transport their first arguments by the phase automorphisms. The transported
presentations belong to classes at a common new regular parameter. Keep the
second arguments $(z,w)$ fixed. In the kernel formula the torus and Cartan
measure factors match separately across groups at all the first arguments
and at $(z,w)$. The two sums therefore acquire the same factor. Apply the old
comparison at the new parameter and use the index identity at $(z,w)$.
Interchanging the two compatible pairs gives the converse.
