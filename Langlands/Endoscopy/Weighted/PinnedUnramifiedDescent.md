# Descent of the pinned diagonalizer and its Galois defects

This is a step toward the unit-discriminant case of Halleck-Dubé,
Lemma 16.17(1), pp. 155–156. Let $F$ be a nonarchimedean local field,
$\Omega$ its separable closure and $L$ the inertia fixed field in $\Omega$.
For an integral model $B$ of a group $G$ over $F$, `GeometricLie.modelPoints B`
is the subgroup of $G(\Omega)$ given by the points of $B$ over the valuation
ring of $\Omega$.

Suppose $G$ is affine. A geometric point fixed by inertia has every affine
coordinate in $L$, so restriction of the coordinate map gives an $L$-point.
The map `towerPoint` back to $G(\Omega)$ intertwines the Galois action with
restriction to $L$, as checked on coordinates. The image belongs to
`modelPoints B` exactly when the $L$-point belongs to the integral subgroup
of the unramified base change of $B$. Indeed a model coordinate in $L$ has
nonnegative valuation in $\Omega$ exactly when it is integral over the
integers of $F$. Since each $F$-automorphism of $L$ lifts to one of
$\Omega$, the same test descends integrality of all defects $g\sigma(g)^{-1}$.

`LocalLieFamily.pinned_unramified` applies this to a local Levi `C`,
`A : C.ToralModel` and an integral regular parameter with toral coordinates
$Z$ whose values on the Levi roots are units. The Levi roots must be closed
under their reflections and the prime characteristic of $F$ must be prime
to the order of the ambient Weyl group. These hypotheses place $Z$ over
$L$ by `RegularParameter.unramified_of_unit_roots`. The pinned diagonalizer
is then fixed by inertia. Assuming `U.unitSteps ≤ modelPoints A.levi`,
all its defects are integral by `LocalLieFamily.pinned_diagonalizer`.
This yields a diagonalizer over $L$ with integral defects. Integrality of
the diagonal Lie vector is a separate condition.
