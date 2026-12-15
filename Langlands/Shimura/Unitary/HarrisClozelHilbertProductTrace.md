# Trace class and trace on Hilbert tensor products

`HilbertProduct H M E` gives a continuous bilinear map $J$ from $H\times M$
to $E$ whose values have dense linear span and satisfy
$$\langle J(x,r),J(y,s)\rangle=\langle x,y\rangle\langle r,s\rangle.$$
For complete spaces, let $A$ and $B$ be trace-class operators on $H$ and $M$.
If a bounded operator $C$ on $E$ sends every $J(x,r)$ to $J(Ax,Br)$, then
`HilbertProduct.traceClass` shows that $C$ is trace class and `HilbertProduct.trace`
gives $\operatorname{tr}(C)=\operatorname{tr}(A)\operatorname{tr}(B)$.

## Origin and proof

This criterion is derived from `NuclearSeries` and `operatorTraceBasis`.
For each factor choose a summable rank-one expansion. Form pairs of the
output vectors using $J$ and do the same for the input vectors. The norm
identity for $J$ gives absolute summability of the new rank-one operators.
On a pure tensor, summing first over the second index and then the first
recovers $J(Ax,Br)$ by continuity in each variable. Totality identifies
the sum with $C$, so `NuclearSeries.isTraceClass` applies.

The trace computation adapts the product basis argument of
`isotypicTraceCompression`. The images of pairs of Hilbert basis vectors
are orthonormal. A vector orthogonal to all of them is orthogonal to every
pure tensor by two basis expansions and therefore vanishes. In this basis
the diagonal entries multiply, and absolute summability permits iterated
summation.
