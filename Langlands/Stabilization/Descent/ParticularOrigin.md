# Changing the rational origin and dualizing the pinned twist

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.OriginStatement` compares the conventions of
`Endoscopy.MW.PinnedTwist` and `Endoscopy.MW.DualTwist` with a specified
pinned automorphism. Work over a number field with an affine group scheme
locally of finite type, rational splitting data $d$ over its algebraic
closure, and a twist $\theta$ of finite geometric outer order. At a rational
point $a$ the new automorphism is $\operatorname{Int}(a)\circ\theta$.
Assume its geometric base change is the group arrow of the given split
pinning isomorphism $b$.

`Aligned d θ a b` states that changing the origin preserves the based
twist and the dual scheme twist. The canonical pinned lift of the original
based twist is $b$, with its stated permutation of the roots. The inverse
of the contravariant coweight map is the forward action of $b$ on
cocharacters. The star action is the ordinary Galois action in this
splitting. On the dual side the finite order scheme twist has an actual
pinned lift with the inverse index permutation. For a point $\kappa$ of
the dual torus the transformed point $\kappa'$ satisfies
$\kappa'(\nu)=\kappa(b_*\nu)$ for every cocharacter. This is the action
obtained by applying `dualPinnedAction` to the inverse based twist.
