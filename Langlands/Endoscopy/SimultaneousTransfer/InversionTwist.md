# The rational inversion chart of the multiplicative group

[Inversion](Inversion.md) computes transfer in the coordinate $F^\times$.
This file identifies the underlying twisted action in that calculation with
the [rational chart](AlgebraicOrbit.md) for an actual algebraic group.
The conventions come from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.3 p. 5 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`). The specialization
and the coordinate comparison here are derived.

Let $F$ be a field in universe zero. For $G=\mathbb G_{m,F}$ (`torus F`),
`twist F` is the power map of exponent $-1$ as an automorphism of group
schemes. Its square is the identity, as seen on arbitrary test schemes.
After base change the same square is inner by the identity point, proving
`finiteOrder`. Commutativity on all test schemes gives `adjoint_eq` for
every rational $p$, so the adjoint action of $p\theta$ is $\theta$.

The equivalence `scalar` evaluates a rational point as a unit. It takes the
rational action of the twist to inversion. Thus `scalar_conj` takes the
conjugation $x^{-1}(p\theta)x$ to the scalar twisted action, whose formula
is $p/x^2$ in unit coordinates. Applying `conjugate_iff` in these coordinates
proves `rational_conjugate_iff`. Restricting the same equivalence to the full
stabilizers gives `stabilizerEquiv`. In characteristic zero the rational
stabilizer therefore has cardinality two by `centralizer_card`.

For a nonarchimedean local field, `scalarHomeomorph` uses the canonical
rational point topology of [Source](Source.md). Continuity in the forward
direction is continuity of evaluation of the identity rational character.
The inverse is the continuous parametrization by scalar units in
`Gm.continuous_affinePointsEquiv_symm_rational`. This identifies the groups
and actions with their topologies. The stabilizer comparison here concerns
rational points and makes no assertion about the connected component.
