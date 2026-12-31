# Proof of the compact product criterion for local occurrence

`heckeFactorOccurrence` proves both parts of `HeckeFactorOccurrenceStatement`.
It combines the simultaneous eigenspace argument of
`CompactProductOccurrenceProof` with the dimension minimization of
`CompactApproximationMinimalProof`. The first part requires compactness
of just one product and uses no topology on the group.

## A closed irreducible subrepresentation

Let $A$ belong to the bicommutant and $B$ to the commutant of the
unitary action $\pi$. The commutant is closed under adjoints by
`Langlands.IsotypicOccurrence.star_mem_commutant`. Taking adjoints in the
commutation relations gives the same property for the bicommutant. Thus
$D=B^*B$ and $F=A^*A$ belong to the commutant and bicommutant respectively,
and $C=(AB)^*AB=FD$ commutes with $D$. Since $AB$ is compact and nonzero,
$C$ is compact, self-adjoint and nonzero. By the compact spectral theorem
it has a nonzero eigenvalue $t$ with finite-dimensional eigenspace $L$.
Restrict $D$ to $L$ and choose an eigenvector there, of eigenvalue $s$.
The full $s$-eigenspace $W$ of $D$ is closed and invariant under $\pi$,
and $W\cap L$ is nonzero.

For any closed invariant $Q\subseteq W$, its orthogonal projection $P_Q$
commutes with $\pi$ by `starProjection_map_of_invariant`, hence also with $F$.
For $x\in W$ both $x$ and $P_Qx$ belong to $W$, where $C=sF$. Thus
$$
CP_Q x=sFP_Qx=sP_QFx=P_Q Cx.
$$
In particular, $P_Q(W\cap L)\subseteq Q\cap L$.

Choose such a subspace $U$ minimizing the positive dimension of $U\cap L$.
Take a nonzero $x$ in this intersection and let $M$ be the closed span
of its orbit. Each bounded operator $\pi(g)$ preserves $M$, and $M$ lies
in every closed invariant subspace containing $x$, including $U$.
For a closed invariant $Q\subseteq M$, if $P_Q x=0$ then
$M\subseteq\ker P_Q$ by cyclicity, so $Q=0$. Otherwise $P_Q x$ belongs to
$Q\cap L$. Since $Q\cap L\subseteq U\cap L$, minimality and finite
dimensionality give $Q\cap L=U\cap L$. Then $x\in Q$, so $Q=M$.
This proves irreducibility. Unitarity makes $M^\perp$ invariant as well.

## Restriction at one place

Fix a global label in `K.fixedLabels` and a place $v\in S$.
The map `atEmbedding` is continuous by `CoordinateData.backward` and
`continuous_ofPlace`. The restricted action is therefore continuous
and inherits the assumed unitarity of the global action. By `Detected`,
a nonzero test operator factors as $AB$ with the required commutation
properties. It is trace class, so `traceClassFactorization` expresses it
as a composition of Hilbert–Schmidt operators. The first factor is compact
by `hilbertSchmidtCompact`, making the product compact.

The first part gives a closed irreducible subspace $M$ of the restricted
action. The induced action on $M$ is continuous, unitary and topologically
irreducible. At the prescribed local datum, `Exhausts` gives a label
and a unitary equivalence from its space to $M$ intertwining the actions.
The equivalence transfers preservation of the inner product to the label.
Composing it with the inclusion gives a nonzero intertwiner since $M$
is nonzero. This supplies `AtFactor` for every fixed global label and every
place in $S$, proving `SingleFactors`.
