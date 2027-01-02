# Proof of the reduction to a pinned torus coset

`pinnedMatrixCoset` proves `PinnedMatrixCosetStatement`.

## Independence of the matrix realization

`TwistedStableBorelPair.exists_diagonalizable_subgroup_of_matrix` puts the
point in a diagonalizable subgroup by changing basis in the closed
realization. Restrict the second representation to that subgroup. The
coordinate Hopf algebra is spanned by group-like elements, by transport
from the group algebra of the diagonalizable model. The comultiplication
and counit identities for the universal matrix allow
`SemisimplePoints.isSemisimple_map_of_span_groupLike` to be applied to
evaluation at the lifted point. The resulting semisimple matrix is the
original matrix in the second representation by functoriality of
restriction.

## A stable Borel pair

Write $s=R(p)z$ and let $\alpha$ denote the pinned automorphism realized
by $z$. The automorphism $\tau=\operatorname{Int}(p)\circ\alpha$ acts in
$R$ by conjugation by $s$. Induction gives $s^i\in R(G)z^i$. Taking
$m>0$ with $z^m=1$ gives $s^m=R(t)$, whence $\tau(t)=t$ by injectivity.
The same computation on rational points gives
$\tau^m=\operatorname{Int}(t)$ as morphisms since the smooth group is
reduced over the algebraically closed field. The power $s^m$ acts
semisimply, so the first part gives all the representation hypotheses of
`twistedStableBorelPair`. This supplies a $\tau$-stable Borel pair.

## Returning to the given pinning

As in `NormChart.parameter_of_pair`, conjugate the pinned negative Borel
pair to the stable pair by $x$. Then $r=x^{-1}p\alpha(x)$ normalizes
both the pinned torus and the negative Borel. Simple transitivity of the
Weyl action on Borels containing this torus implies that $r$ centralizes
the torus. The maximal torus is its own centralizer, so $r$ comes from a
torus point. Conjugating $s$ by $R(x^{-1})$ gives $R(r)z$.
