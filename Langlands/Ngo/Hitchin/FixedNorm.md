# The norm to the fixed group

For a finite group $G$ acting on a commutative group scheme $K$ over $S$,
let $W$ be a power of $K$ with coordinates indexed by $G$. This is a
scheme-level construction for the norm and the differences that appear in
the Picard component argument of Ngô, *Fibration de Hitchin et endoscopie*,
Lemma 6.6, pp. 30–32, used in *Le lemme fondamental pour les algèbres de
Lie*, Proposition 4.10.3. The identities here are derived from the group
action and apply to general commutative group schemes.

In additive notation `coboundary` sends $x$ to $(gx-x)_g$. Its kernel
`fixedGroup` represents the simultaneous fixed points on arbitrary test
schemes by `fixed_points`. The inclusion is a closed immersion if $W$ is
separated over $S$, so the group is affine over $S$ if also $K$ is affine.

Reindexing the sum by left and right translation gives invariance in both
variables. Hence $N(x)=\sum_g gx$ defines `fixedNorm` from $K$ to the fixed
group and kills the image of `actionRelations`, which sends $(x_g)_g$ to
$\sum_g(gx_g-x_g)$. This yields `toNormKernel` from $W$ to the kernel of
$N$. On the fixed group the norm restricts to multiplication by $|G|$.
By evaluating the differences on the diagonal one obtains $N-|G|$ as an
endomorphism of $K$. Consequently the **negative** diagonal followed by
`toNormKernel` induces multiplication by $|G|$ on the norm kernel.
These factorizations are integral. Smoothness, the neutral component and
exactness on Picard components are separate geometric questions.
