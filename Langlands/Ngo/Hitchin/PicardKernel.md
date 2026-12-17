# The kernel defining the global defect

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.9.1 and (4.9.2), p. 69, defines $\delta_a$ as the
dimension of the kernel $R_a$ of the map from the Picard stack of $J_a$
to that of $J_a^\flat$. A point of the kernel includes a trivialization
after extension of structure group.

For a comparison homomorphism $j:J\to K$ of commutative group schemes on
$X/B$, `kernelAction` is the translation action of $J$ on $K$ via $j$.
`kernelAction_apply` gives the formula $g\cdot y=j(g)y$. Thus a reduction
of the trivial $K$-torsor to $J$ is described by a left $J$-torsor $P$
and a map $b:P\to K$ satisfying $b(gp)=j(g)b(p)$. Indeed the associated
trivialization sends a representative $(p,y)$ to $y b(p)$, and evaluation
at $y=1$ recovers the map. This explains the use of quotient objects in
`picardKernelFiber`. The fibre over a test $T$ uses the pulled-back action
on $T\times_B X$. `quotientClasses` passes to isomorphism classes using
the identity and composition isomorphisms for restriction of quotient
objects. Restriction along the family of curves gives `picardKernel`.

`PicardKernelRepresentation` requires an affine group scheme locally of
finite type over $B$ representing this presheaf, uniqueness of arrows in
the groupoids, and multiplication induced by contracted products and
multiplication of the equivariant maps. The affine structure morphism is
quasi-compact. The classifying point is surjective on each test and
identifies exactly isomorphic reductions. The Yoneda comparison of any
two representations gives an isomorphism of the underlying schemes.
Their topological Krull dimensions agree by the induced homeomorphism.

Over a field, `HasGlobalDefect X j d` asserts that such a representation
exists with Krull dimension $d$. The comparison proves uniqueness of $d$.
`globalDefect` extracts this number given existence, with the exact
criterion `globalDefect_eq_iff`. Application to $j:J_a\to J_a^\flat$
requires the construction of that comparison and existence of the
representing group of finite dimension. The identification with the
normalization formula of Corollary 4.9.4 is separate.
