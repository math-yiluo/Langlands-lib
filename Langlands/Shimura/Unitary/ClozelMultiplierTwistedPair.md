# The pair and finite actions after the multiplier norm twist

`clozelCompactMultiplierCharacter` and `clozelFiniteMultiplierCharacter`
restrict the norm twist to the archimedean centralizer and the finite
adelic group. The finite character has open kernel, since that kernel
contains the open subgroup found by
`clozelMultiplierNormOnPoints_exists_open_finite`.

`clozelMultiplierLieTwist` shifts a Lie action by the scalar
multiplier differential. It uses the automorphism of the enveloping
algebra from `ClozelAutomorphicMultiplierTwist`.
`isGKModule_clozelMultiplierTwist` verifies the Harish-Chandra axioms
for this Lie action and the compact character twist. Compact orbit
spans stay finite-dimensional and the matrix coefficients are products
of continuous functions. Along a tangent curve, the derivative of
the norm character agrees with its derivative along the exponential
of the same tangent vector. Differentiating the product gives the
shifted Lie action. The multiplier differential is invariant under
the adjoint action.

An invariant subspace for the twisted pair is invariant under
the original pair by inverting the compact scalar and subtracting the
Lie scalar. This proves preservation of irreducibility. For
admissibility, an intertwiner into the twisted compact action is an
intertwiner into the original action from the inverse character
twist of the continuous matrix type.
