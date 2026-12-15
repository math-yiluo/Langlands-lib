# The two Levi classes on the split side of an inverse Cayley transform

Let $\mathfrak h$ be a θ-stable Cartan with real root triple $P$, coroot $H$
and reflection representative $w$. Suppose the inverse Cayley Cartan is compact
and the split component of $Q$ is attached to $\mathfrak h$.
`splitLeviPoint` and `reflectedLeviPoint` view a point $b$ of the Cartan subgroup
and $wbw^{-1}$ as elements of the Levi $L$ of $Q$.

The split dimension drops by one in `finrank_inverseCayleyCartan_splitPart`.
The transformed split part vanishes by compactness, so the nonzero coroot spans
the entire attaching split component and $L$ is its pointwise stabilizer.
The reflection negates $H$ and carries the Cartan subgroup into $L$ by conjugation.

Assume `IsConnectedRealPoints`. If $b$ is regular and $gbg^{-1}\in L$, then
$\operatorname{Ad}(g^{-1})H$ belongs to the fixed algebra of $b$, which equals
$\mathfrak h$. This vector is self-adjoint by
`adjoint_mem_pSpace_of_mem_thetaStableCartan`, so it is proportional to $H$.
Trace invariance and positivity force the scalar to be $1$ or $-1$.
Thus either $g$ or $gw^{-1}$ belongs to $L$.

Assume also that the group is connected as a topological space.
The compact Cartan implies that the norm-one group is the entire group. If the
centralizer of $b$ is contained in the Cartan subgroup, a Levi element $m$
conjugating $b$ to $wbw^{-1}$ would give $m^{-1}w$ in the Cartan subgroup and
hence $w\in L$, which contradicts its action on $H$. This proves that the two
points represent distinct Levi classes. `isLeviClassRepresentatives_pair` uses
the two possibilities for $g$ to prove existence and uniqueness of the
representative in this pair.

The centralizer inclusion holds almost everywhere by
`ae_centralizer_le_cartanSubgroup`. Applying `inducedCartanCharacter` to this
pair gives `ae_inducedCartanCharacter_pair`. For basic data and regular
characters as in that formula, almost everywhere on the regular part of the
attaching Cartan the induced character multiplied by the positive square root
of the absolute Weyl discriminant equals the sum of the two inducing terms.
