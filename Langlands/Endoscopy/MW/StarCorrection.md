# Inner correction and the semilinear lift of the star action

The pinned Galois actions used in Mœglin and Waldspurger, vol. 1,
I.1.5, p. 9, act on the based root data. `StarCorrectionStatement`
relates the corresponding semilinear lift on a group to ordinary scalar
descent, before comparing two different groups.

Let $k$ be an algebraically closed extension of $F$ and let $G$ be an
affine group scheme locally of finite type over $F$ with
`GaloisPinningData` over $k$. These data include a torus over $F$ and
a split pinning over $k$. For each $F$-automorphism $\sigma$ of $k$,
`starTorusPoint` pulls a geometric torus point back along $\sigma$ and
then applies the torus isomorphism in the canonical pinned lift of the
star action.

The statement gives $v\in G(k)$ such that the lifted semilinear group
isomorphism is canonical descent followed by conjugation by $v$. This
point satisfies `CentralFibre.IsCorrection`. In the given torus embedding
$i$, the image of `starTorusPoint` at $t$ is
$v\,\sigma(i(t))\,v^{-1}$. The statement concerns each $\sigma$ separately
and imposes no cocycle condition on a choice of points $v$.
