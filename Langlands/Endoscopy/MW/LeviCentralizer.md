# Recovering the Levi space from its split center

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1 (10) and its proof, pp. 55–56
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
recover a Levi space as the centralizer of its [fixed split center](SplitCenter.md).

`twistedCentralizer θ i U` is the set of points $z$ of the twisted
space over $U$ such that the adjoint action of $z$ fixes the map $i$
from a torus to the group. It tests the equality
$$
z\theta(i(x))z^{-1}=i(x)
$$
after every further base change and for every torus point there.

`LeviCentralizerStatement` uses the field chart and the finite geometric
outer order condition of [Source](../SimultaneousTransfer/Source.md).
This means that some positive power of the automorphism becomes inner
over the algebraic closure. The statement first asserts this condition
for the restricted automorphism at the chosen [Levi origin](Parabolic.md).
For every choice of the split center $C=A_{\widetilde M}$ it gives
a cocharacter of $C$ defining the original parabolic $P$ in $G$ with
centralizer $M$. In particular it realizes the cocharacter used in the
proof of (10). The two centralizer identities are
$$
Z_G(C)=M,\qquad Z_{\widetilde G}(C)=\widetilde M .
$$
The first equality is an equality of subgroup functors. The second holds
on every test scheme over the field.
