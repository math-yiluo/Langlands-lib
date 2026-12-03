# Galois equivariance of the generic Fourier comparison at infinity

The generic point of the strict trait at infinity lies in the affine chart of the dual
projective line. The comparison in [the Fourier trait restriction](FourierTraitRestriction.md)
uses that common generic point and the identification of the affine restriction of the
compactified transform with the arithmetic transform. This is the generic comparison of
Laumon (1987), (2.3.3.1)(iii), p. 161.

`pullbackSquareComparison_equivariant` is the derived pullback identity used in the proof.
It compares two ways of pulling back an input along a commutative square, when automorphisms
of the two charts fix the projections. The square comparison followed by the pullback of
a morphism on the affine chart is equivariant. The proof uses `compOfEq_inputComparison` for
the square, cancels the comparison with the pullback of the composite, and then uses
naturality for the extra morphism.

For `isInfiniteFourierGenericRestrictionEquivariant`, the two factorizations of the generic
point agree by `infiniteFourierGenericToLine_comp`. The equations fixing the projections are
`infiniteFourierGenericToLine_galois` and `fourierStrictTargetMap_galois`. Factoring the generic
comparison through the pullback along the common composite gives the square comparison.
The extra morphism is the ambient realization of the affine restriction isomorphism, so the
pullback identity yields exactly the required descent equation.

In the Lean proofs, the applications of `map_comparison_equivariant`, `comp_factor` and
`pullbackSquareComparison_equivariant` take their arrows from the goal and from the
factorization equations. Each application is checked with `applyWithOpaque` from
[`AbstractDefinitionalEquality`](../../Tactic/AbstractDefinitionalEquality.md). The derived
pullback functors, their composition comparisons, `pullbackSquareComparison`,
`boundedConstructibleUpperStarCompatibility` and `infiniteFourierGenericRestrictionIso` are
parameters of that check.

The factorization of the generic comparison into the inverse composition comparison for the
square, the composition comparison for the affine chart and the pullback of the affine
restriction isomorphism holds by definition. The local tactic `note_cast` proves it from
reflexivity. It unfolds `infiniteFourierGenericRestrictionIso` on both sides and then
transfers the proof with `castWithOpaque`. The derived pullback functors, their composition
comparisons, `boundedConstructibleArithmeticFourier`,
`boundedConstructibleUpperStarCompatibility` and `extendedFourierKernelRestrictionIso` are
parameters of that check. `compactifiedArithmeticFourier` stays transparent, because the
statement of `extendedFourierKernelRestrictionIso` is written with its defining composite.

Both theorems wrap their tactic proofs in the local tactic `inline_definitions`. It replaces
every local definition in the finished proof term by its value with `inlineLocalDefinitions`.
This way the kernel never compares a local definition with its value underneath a projection.
The last step of the generic theorem uses the local tactic `as_aux_theorem`, so that step is
checked as a separate auxiliary theorem.
