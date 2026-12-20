# The order of the pinned automorphism

`PinnedOrderStatement` derives the component order condition used for the
semidirect product in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.2, p. 142, from the group bound of §2.1 and the pinning of
p. 122.

Let $F$ be a nonarchimedean local field of characteristic zero and $p$
its residue characteristic. Suppose an affine group $G$ satisfies
`WaldspurgerGroupBound F G` and a finite order automorphism $\theta$ of
$G$ preserves a split pinning after extension to an algebraic field
extension $L/F$. Then $p$ is coprime to the order of $\theta$.

This applies to the pinned lift in `TwistedLeviModel` by taking $L$ to
be the inertia fixed field. The exponent of the Galois differences of
the correcting torus element is a separate condition.
