# Lifting by summing translates

`GlobalLift.lift_equivariant` combines the evaluation lattice of `Lattice` with `norm_pairing` of `Tensor`. Use additive notation for character groups. Let $L:B\to Q$ be a continuous equivariant homomorphism, $D$ the lattice and $q:G\to\Gamma$ the finite action map. The evaluation pairing
$$
 f(b\otimes d)=d(Lb)
$$
is invariant under the diagonal action by contragredience. Each restriction at fixed $d$ is continuous. The hypotheses on $B$ give an additive character $t$ on $B\otimes D$ with these continuity properties and $tN=f$.

For each $b$ form a function $v(b)\in V=C^\Gamma$ by $v(b)(a)(m)=t(b\otimes e(a,m))$. The lift is
$$
 u(b)=\sum_{g\in G} g^{-1}v(gb).
$$
`averaged` uses the product in the original multiplicative notation. Each term is continuous in $b$ by evaluation and continuity of the action on $B$. Reindexing by right multiplication gives equivariance.

For each $a,m$, evaluating the projection of the $g$-term gives $t(gb\otimes g e(a,m))$. In `term_project` the subtraction in the formula for $g e(a,m)$ gives exactly the division in `InducedCentre.project`. Summing gives $tN(b\otimes e(a,m))=e(a,m)(Lb)$. These evaluations determine each normalized function, so $\pi u=L$.
