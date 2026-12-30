# Left-invariant seminorms on a fixed compact support

Let $G$ be a Hausdorff second countable real Lie group with finite-dimensional
model space $E$. In a choice of group coordinates on a real twisted space,
fix a compact set $K$ and give `testsOn E K` the subspace topology of
`testTopology E G`. These are smooth complex tests vanishing off $K$.

For a Lie algebra vector $X$, let $D_X f(g)$ be the directional derivative
at the identity of $h\mapsto f(gh)$ along $X$. This operator commutes with
left translations. For $w=[X_1,\ldots,X_j]$, `listDirectionalDerivative`
applies $D_{X_1}$ first and $D_{X_j}$ last. The empty word acts by the
identity. Write $D_w$ for the resulting operator.

`InvariantSeminormStatement` says that the functions

$$
p_w(f)=\sup_{g\in K}|D_w f(g)|
$$

are continuous complex seminorms. The supremum is the norm in $C(K,\mathbb C)$,
so it is zero for empty $K$. For each continuous complex seminorm $q$ on
this support space there are a finite set $s$ of words and $C>0$ with

$$
q(f)\le C\sum_{w\in s}p_w(f)
$$

for all its tests.

This is a derived comparison for Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, V.1.2, p. 470, the seminorm convention
for (2). In particular it allows the seminorm at a fixed order in
`EllipticEstimates` to be replaced by one of the displayed finite sums,
absorbing $C$ in each differential operator. The replacement depends on the
original seminorm and support, so any uniformity in the spectral indices is
preserved. The comparison uses inversion to convert derivatives of the left
regular action in `ArchTest` into left-invariant derivatives.
