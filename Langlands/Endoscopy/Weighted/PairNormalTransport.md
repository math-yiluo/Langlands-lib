# Galois transport after removal of the exceptional coroot factor

This is a calculation for the unramified pair in Halleck-Dubé,
Lemma 16.21, pp. 159–160. It applies `UnramifiedRootScale` to the
integral part of the defect in `UnramifiedCoroot`.

Write $L$ for the inertia fixed field. Suppose the toral coordinates
lie in $L$, let $z$ be the oriented exceptional root value and fix an
integral root lift with root maps. For $\sigma\in\operatorname{Gal}(L/F)$,
write the defect of the pinned diagonalizer as $f_\sigma n_\sigma$.
Here $f_\sigma$ is $1$ if $\sigma z=z$ and the exceptional coroot
evaluated at $z$ otherwise. `normalAct` assigns to each $\sigma$ the
automorphism $x\mapsto n_\sigma\sigma(x)n_\sigma^{-1}$. No assertion
that this assignment is a homomorphism on the whole group is needed.

The torus is commutative, so its elements induce the identity on it
by conjugation. Hence removing $f_\sigma$ leaves the normalizing
isomorphism unchanged after passage to the separable closure. On
torus points over $L$ the automorphism agrees with `PairPositions.act`.
It preserves membership in the integral subgroup in both directions
since $n_\sigma$ belongs to it.

Under the integral hypothesis on the local Levi, `normalAct_upper`
gives $c\in L^\times$ of valuation zero such that for every $s\in L$
the image of the upper coordinate at $s$ is the upper coordinate at
$c\,\sigma(s)$ when $\sigma z=z$, and the lower coordinate there
otherwise. The proof lifts $\sigma$ to the separable closure and uses
`DefectAction.exceptional_image` to select the target coordinate.
