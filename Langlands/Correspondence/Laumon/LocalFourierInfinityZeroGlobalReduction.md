# The second transform of `j_!F` at the origin from the phase at infinity

Module `Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGlobalReduction`, namespace
`Langlands.Henniart.Laumon`.

This module states and proves `LocalFourierInfinityZeroGlobalReductionStatement`. The statement
says that the finite-target phase statement `LocalFourierFiniteTargetPhaseLiftStatement` (module
`LocalFourierFiniteTargetPhaseLift`) and the inversion formula
`ArithmeticFourierInversionStatement` (module `FourierRealization`) together imply
`LocalFourierInfinityZeroGlobalStatement` (module `LocalFourierLeftCompositionReduction`). The
proof is `localFourierInfinityZeroGlobalReduction`. The module proves the implication, not the
three statements.

## Source

Laumon (1987), (2.5.6), printed p. 169, first display: for a lisse sheaf `F` on `𝔾_m = A - {0}`
tame at `∞`, with `j : 𝔾_m → A` the inclusion, the degree-zero vanishing cycles at the origin of
the second Fourier transform of `j_!F` are `F^(∞',0)` of the restriction of the first transform
to the punctured trait at `∞'`. Laumon obtains this from Proposition (2.3.2.1) (iii), printed
p. 160, and Lemme (2.4.2.1) (ii), printed p. 162. By the inversion formula (Théorème (1.2.2.1),
printed p. 141, and Corollaire (1.2.2.3), printed p. 143), the second transform is
`a^*j_!F(-1)`, whose stalk at the origin is zero, so those vanishing cycles are the restriction
to the punctured trait `η₀` at the origin. `LocalFourierFiniteTargetPhaseLiftStatement` is the
comparison for a family of perverse complexes whose transforms vanish at the origin. The
implication proved here is its specialization to the perverse complexes `𝓕ψ(j_!F[1])`.

## The statement

`LocalFourierInfinityZeroGlobalReductionStatement` is the implication

`LocalFourierFiniteTargetPhaseLiftStatement.{u, u + 2, u + 1} → ArithmeticFourierInversionStatement.{u} → LocalFourierInfinityZeroGlobalStatement.{u}`.

The universe parameters of the first premise are those of the category
`(gmTameAtInfinity k ℓ).FullSubcategory` of lisse sheaves on `𝔾_m` tame at `∞` (objects in
`Type (u + 2)`, morphisms in `Type (u + 1)`). This is the source category of
`LocalFourierInfinityZeroGlobalStatement`. The conclusion says: for every finite field `k`,
prime `ℓ ≠ char k`, nontrivial `ψ` and compatible system `S`, the functor
`F ↦ 𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀` (`gmFourierSquareZeroFunctor`) lifts the phase `.infinityZero`
(`F^(∞',0)`) on the inputs `F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'` (`gmFourierDualInfinityFunctor`), on lisse
sheaves tame at `∞` (`IsLocalFourierLisseLift`).

## Auxiliary declarations

- `fourierOrigin_comp_fourierNegation`: the reflection `x ↦ -x` fixes the origin
  (`AffineSpace.zeroSection_comp_neg`).
- `disjoint_range_gmOpen_origin`: the image of the origin does not meet `𝔾_m`. The origin is the
  rational point `0`, which is not in `𝔾_m` (`fourierPoint_zero_not_mem_gmOpen`).
- `isZero_origin_zeroExtendedShift`: the derived pullback of `j_!F[1]` along the origin is zero.
  On underlying complexes it is the shift of the pullback of an extension by zero along a map
  whose image does not meet the open set
  (`isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint`).
- `isZero_origin_inversionTarget`: the derived pullback along the origin of
  `a^*(j_!F[1]) ⊗ Q̄ℓ(-1)`, the value of the target of the inversion formula, is zero. Pullback is
  strong monoidal (`Functor.Monoidal.μIso`, `Functor.Monoidal.εIso`), so it is the tensor product
  of the pullback of `a^*(j_!F[1])` with the pullback `W` of the Tate twist. Tensoring with `W` is
  an equivalence (`tensorRightEquivalenceOfTensorIso`), since `W` has the tensor inverse given by
  the pullback of `Q̄ℓ(1)` (`boundedConstructibleTateTwistTensorNegIso`), so it preserves zero
  objects. The pullback of `a^*(j_!F[1])` along the origin is the pullback of `j_!F[1]` along
  `a ∘ 0 = 0` (`boundedConstructibleUpperStarComp`), which is zero.
- `fourierShiftedEndIso`: `𝓗⁻¹(𝓕ψ(K[1]))|η_e ≅ 𝓗⁰(𝓕ψ(K))|η_e`, naturally in `K`, from
  `arithmeticFourierShiftIso` and `lineEndCohomologyShiftIso` (module
  `LocalFourierZeroInfinityGlobalReduction`).
- `gmFourierSquareShiftedZeroIso`: `𝓗⁻¹(𝓕ψ(𝓕ψ(j_!F[1])))|η₀ ≅ 𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀`, naturally
  in `F`, by moving the shift `[1]` through both transforms.

## The proof

`localFourierInfinityZeroGlobalReduction` takes an inversion isomorphism
`α : 𝓕ψ ⋙ 𝓕ψ ≅ a^*(-) ⊗ Q̄ℓ(-1)` from the first part of `ArithmeticFourierInversionStatement`. It
applies the finite-target phase statement to the category
`C = (gmTameAtInfinity k ℓ).FullSubcategory`, with inclusion `ι`, and to
`K = ι ⋙ gmZeroExtensionFunctor k ℓ ⋙ [1] ⋙ 𝓕ψ`, that is `F ↦ 𝓕ψ(j_!F[1])`. Its hypotheses hold
for every `F`:

1. `𝓕ψ(j_!F[1])` is perverse: `isCurvePerverse_fourier_zeroExtendedShift`, using
   `zeroExtensionPerverse`;
2. the stalk at the origin of `𝓕ψ(𝓕ψ(j_!F[1]))` vanishes: it is isomorphic, through `α`, to the
   stalk of `a^*(j_!F[1]) ⊗ Q̄ℓ(-1)`, which vanishes by `isZero_origin_inversionTarget`.

The conclusion is a lift by `F ↦ 𝓗⁻¹(𝓕ψ(𝓕ψ(j_!F[1])))|η₀` on the inputs
`F ↦ 𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞'`. The inputs are carried to `gmFourierDualInfinityFunctor` along
`gmFourierShiftedDualInfinityIso` (module `LocalFourierZeroInfinityGlobalReduction`), with
`IsLocalFourierLisseLift.ofInputIso` (module `LocalFourierLisseLiftInputs`). The lifting functor is
carried to `gmFourierSquareZeroFunctor` along `gmFourierSquareShiftedZeroIso`, with
`IsLocalFourierLisseLift.ofIso`. The result is the conclusion of
`LocalFourierInfinityZeroGlobalStatement`.
