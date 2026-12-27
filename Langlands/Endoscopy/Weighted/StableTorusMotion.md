# Stable transport of rational Lie stabilizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 144–146, compares measures in the passage to a covering group.
To track the largest compact subgroup when changing rational classes
inside one stable class, one needs a topological identification of the
rational stabilizers. This module derives that identification for the
adjoint action when the geometric stabilizer is commutative.

Suppose \(g x=y\) for two fixed points. For every coefficient
automorphism \(\sigma\), the defect \(g^{-1}\sigma(g)\) fixes \(x\).
It therefore commutes with every element \(s\) stabilizing \(x\).
Conjugation of \(s\) by \(\sigma(g)\) agrees with conjugation by \(g\).
Cancellation proves that \(gsg^{-1}\) is fixed exactly when \(s\)
is fixed. `rational_conj_iff` also checks stabilizer membership in both
directions.

For affine groups locally of finite type, `map_stabilizer_iff` identifies
the image of the rational stabilizer inside the geometric group using
Galois descent of points, naturality of the adjoint action, and
injectivity of scalar extension of Lie vectors. Over a nonarchimedean
local field of characteristic zero, `stabilizerEquiv` uses the
evaluation topology over the separable closure. The inclusion of the base
field is inducing for the spectral norm. Consequently rational points
embed topologically, and `BaseChange.subgroupMapContinuousMulEquiv` identifies each subgroup with
its image. Restricting conjugation between these images gives the
continuous multiplicative equivalence and its formula after extension of
scalars. The conjugating element itself may be nonrational.
