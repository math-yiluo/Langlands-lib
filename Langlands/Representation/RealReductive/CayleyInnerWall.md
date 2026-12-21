# A connected inner sum at an outer Cayley wall

Let $G$ be connected and satisfy `IsConnectedRealPoints`. Fix a real root
triple with a theta-stable Cartan and compact inverse Cayley Cartan $T$.
Let $Q$ be a parabolic pair whose split part is that of the given Cartan,
$M$ its zero Levi, $c$ the corresponding coroot sign in $M$, and
$U=M^\circ\langle c\rangle$. For any parabolic pair $B$ of $M$,
`innerWallSign` realizes $c$ in the compact Levi of $B$. Indeed $c$ is a
square of a compact reflection representative, and centrality in $M$ makes
it centralize the split part of $B$.

Consider normalized induction from a unitary coefficient of $P$ at an
imaginary exponent. Assume the split part of $Q$ lies in that of $P$,
the regular element of $Q$ lies in the closed positive chamber for $P$,
and the exponent vanishes on the split part of $Q$. Take $B$ to be the
inner parabolic pair in $M$ given by induction in stages. Assume the
transported coefficient satisfies `IsComponentExtensionInduction` for $U$,
with component coefficient $\tau$ and scalar $b$ on $c$. Suppose the inner
induction on $M^\circ$ from $\tau$ at the inner exponent has an orthogonal
sum indexed by a finite type $I$. Its summands must satisfy
`IsConnectedWallTerm` for the indicated parameters and positive systems
with common residual sign $b$. In particular the outer parameters are
regular on compact roots and vanish on the simple inverse Cayley root.

`exists_adjacentSum_of_innerInduction` gives the original induction as an
orthogonal sum indexed by $I\times\{0,1\}$ of irreducible unitary fine
limits on $G$. Both terms for each index use its parameter on $T$. Their
positive systems differ by reversing the inverse Cayley root.
`hasFineInductionSum_of_innerInduction` gives length $2|I|$, and
`hasCayleyDecomposition_of_innerInduction` gives the transformed decomposition.

The proof applies `scalarExtensionInduction_of_extension` inside $M$.
Since $c$ is a central involution, the connected subgroup and its translate
by $c$ cover $U$. The resulting scalar extension model allows
`exists_adjacentSum_of_connectedWallTerms` to double the connected sum.
The outer exponent is zero, so the inverse of the isometry from
`exists_zeroLeviParabolicInductionEquivalence` transports this orthogonal
sum to the original induction. Reindexing and the full Levi realization of
fine limits give the two final consequences.
