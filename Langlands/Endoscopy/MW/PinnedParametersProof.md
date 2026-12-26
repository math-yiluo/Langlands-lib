# Proof of the pinned comparison

`pinnedParameters_spec` proves `PinnedParametersStatement`, the comparison of
the pinned central Weil classes of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.5, with central parameters in
fundamental group coordinates and their characters.

First consider any surjection $f:Y\to M$ from the cocharacter lattice of a based root datum with kernel the integral coroot span. Precomposition carries complex characters of $M$ into the coroot annihilator and is injective by surjectivity. Conversely, writing $\mathbb C^\times$ additively, a central point kills the span, so `LinearMap.liftOfSurjective` descends it to a character of $M$.

Suppose the uncorrected Galois action intertwines with the one on $M$. In the dual action one evaluates at the image under the inverse Galois element. The Weyl element correcting the action to preserve the base fixes every central point by `dualAction_weyl_dualCentre`. Thus the character equivalence intertwines the pinned action as well. Applying it pointwise gives a multiplicative equivalence of continuous cocycles. Continuity in the reverse direction follows by lifting each $m\in M$ to a cocharacter, since the topology is defined by the evaluations at those $m$. The equivalence transports coboundary witnesses both ways, so `centralClass_eq_iff` detects the same relation.

For the pinning of an algebraic group the inclusion is closed by faithfully flat descent, then maximality follows by reflection from the algebraic closure. `LocalDuality.maximalTorusQuotient` with `LocalDuality.torusFundamental` supplies the surjection and kernel, and `torusFundamentalMap` supplies equivariance. Coordinate evaluation determines each pinned cocycle and thus determines the equivalence uniquely.

The composite of this equivalence with the pinned class map is surjective. Its kernel is killed by the given character family because the latter is constant on coboundary classes. `MonoidHom.liftOfRightInverse` descends the character family to the quotient. Lifting a class to a cocycle proves uniqueness and continuity of each value.
