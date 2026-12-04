# The transform of `j_!F` at `∞'` from the finite-origin phase

Module `Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalReduction`, namespace
`Langlands.Henniart.Laumon`.

This module states and proves `LocalFourierZeroInfinityGlobalReductionStatement`: the
finite-origin phase statement `LocalFourierOriginPhaseLiftStatement` (module
`LocalFourierOriginPhaseLift`) implies `LocalFourierZeroInfinityGlobalStatement` (module
`LocalFourierLeftCompositionReduction`). The proof is `localFourierZeroInfinityGlobalReduction`.
The module does not prove either of the two statements; it proves the implication.

## Source

Laumon (1987), (2.5.6), printed p. 169, second display: for a lisse sheaf `F` on
`𝔾_m = A - {0}` tame at `∞`, with `j : 𝔾_m → A` the inclusion, the restriction of the Fourier
transform of `j_!F` to the punctured trait `η'_∞'` at the infinity of the dual line is
`F^(0,∞')(F|η₀)`. Laumon obtains it from Proposition (2.3.3.1) (iii), printed p. 161, and Lemme
(2.4.2.1) (i) and (iii), printed p. 162, applied to the perverse sheaf `K = j_!F[1]`, whose
restriction to the trait at `0` is the shifted extension by zero `(F|η₀)_![1]`, together with the
vanishing of `F^(∞,∞')` on tame modules in (2.5.3), printed pp. 165–167.
`LocalFourierOriginPhaseLiftStatement` is that comparison for a family of perverse complexes, so
the implication proved here is its specialization to `K = j_!F[1]`.

## The statement

`LocalFourierZeroInfinityGlobalReductionStatement` is the implication

`LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} → LocalFourierZeroInfinityGlobalStatement.{u}`.

The universe parameters of the premise are those of the category
`(gmTameAtInfinity k ℓ).FullSubcategory` of lisse sheaves on `𝔾_m` tame at `∞` (objects in
`Type (u + 2)`, morphisms in `Type (u + 1)`), which is the source category in
`LocalFourierZeroInfinityGlobalStatement`. The conclusion says: for every finite field `k`, prime
`ℓ ≠ char k`, nontrivial `ψ` and compatible system `S`, the functor
`F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'` (`gmFourierDualInfinityFunctor`) lifts the phase `.zeroInfinity`
(`F^(0,∞')`) on the inputs `F ↦ F|η₀` (`gmEndRestriction k ℓ .zero`), on lisse sheaves tame at
`∞` (`IsLocalFourierLisseLift`).

## Auxiliary declarations

- `originTraitShiftedRestrictionShiftIso`: `[1] ⋙ (-)|_{T₀}[-1] ≅ (-)|_{T₀}` on bounded
  constructible complexes on the line, from the commutation of the inclusion of bounded
  constructible complexes and of `L(endTraitToChart k .zero)^*` with shifts.
- `gmLisseComplexOriginPullbackIso`: the derived pullback along
  `puncturedEndToGm k .zero : η₀ ⟶ 𝔾_m` of a lisse sheaf placed in degree `0` is the pulled-back
  lisse sheaf in degree `0`, naturally (derived pullback of an exact functor and the comparison of
  adic and condensed pullbacks).
- `gmZeroExtensionOriginIso`: the natural isomorphism
  `(j_!F[1])|_{T₀}[-1] ≅ j₀!(F|η₀)` of functors of `F`, where `T₀` is the henselian trait at the
  origin, `η₀` its generic point and `j₀ : η₀ → T₀`. It combines the two previous isomorphisms
  with base change for the extension by zero along the cartesian square
  `isPullback_puncturedEndToGm_zero` (`η₀ = T₀ ×_A 𝔾_m`). That base change
  (`openLowerShriekBaseChangeIso`, private) is proved in the first section: the exchange
  morphism of the square is invertible after restriction to `η₀` (both extensions by zero are
  fully faithful) and after restriction to the closed complement (both sides vanish there), and
  these two restrictions jointly detect isomorphisms. The module `FourierEndZeroExtension`
  proves the same base change as private declarations.
- `homologyFunctorShiftOneIso`: `H⁻¹(K[1]) ≅ H⁰(K)` in a derived category, from the shift
  sequence of the homology functors.
- `lineEndCohomologyShiftIso`: `𝓗⁻¹(K[1])|η_e ≅ 𝓗⁰(K)|η_e`, naturally in `K`, for
  `lineEndCohomologyFunctor`; it is the preimage under the fully faithful inclusion of lisse
  sheaves of the isomorphism of underlying functors.
- `arithmeticFourierShiftIso`: `𝓕ψ(K[1]) ≅ 𝓕ψ(K)[1]`, naturally in `K`. The transform
  `boundedConstructibleArithmeticFourier` is `F₀ ⋙ [1]` with
  `F₀ = Rpr'_!(pr^*(-) ⊗ Lψ(xx'))`, and `F₀` commutes with shifts (pullback, tensor product with
  a fixed complex and proper pushforward do).
- `gmFourierShiftedDualInfinityIso`: `𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞' ≅ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'`,
  naturally in `F`, composed from the two previous isomorphisms.
- `isTameEndLisse_of_iso`: tameness (`IsTameEndLisse`) is invariant under isomorphism of lisse
  sheaves on a punctured end trait, since an isomorphism induces a bijection of geometric stalks
  compatible with the monodromy actions.
- `isTameEndLisse_zeroExtendedShift`: if `F` is tame at `∞` (`IsTameLisseAt k ℓ .infinity F`),
  then `𝓗⁻¹(j_!F[1])|η_∞` is tame, because it is isomorphic to `F|η_∞`
  (`nonempty_infinityEndSheaf_iso`, using `zeroExtensionPullback`).
- `triangle_mk_zero_mem_distTriang`: in a pretriangulated category, a triangle
  `G(0) ⟶ A ⟶ B ⟶ G(0)[1]` with zero outer arrows and an isomorphism `A ≅ B` in the middle is
  distinguished, for a functor `G` preserving zero morphisms. It is isomorphic to the
  contractible triangle `0 ⟶ A ⟶ A ⟶ 0[1]`.

## The proof

`localFourierZeroInfinityGlobalReduction` applies the finite-origin phase statement to the
category `C = (gmTameAtInfinity k ℓ).FullSubcategory` of lisse sheaves on `𝔾_m` tame at `∞`, with
inclusion `ι`, and to

- `K = ι ⋙ gmZeroExtensionFunctor k ℓ ⋙ [1]`, that is `F ↦ j_!F[1]`;
- `V = ι ⋙ gmEndRestriction k ℓ .zero`, that is `F ↦ F|η₀`;
- `q` the restriction along `ι` of the natural isomorphism `gmZeroExtensionOriginIso`.

Its hypotheses hold for every `F`:

1. `j_!F[1]` is perverse: `isCurvePerverse_zeroExtendedShift`, using `zeroExtensionPerverse`;
2. its cohomology sheaves are lisse on `𝔾_m`: `isAdicLisseSheaf_zeroExtendedShift_on_gm`;
3. `𝓗⁻¹(j_!F[1])|η_∞` is tame: `isTameEndLisse_zeroExtendedShift`;
4. with `P = 0`, the triangle `Lb^*0 ⟶ (j_!F[1])|_{T₀}[-1] ⟶ j₀!(F|η₀) ⟶ Lb^*0[1]` with zero
   outer arrows and second arrow `q F` is distinguished: `triangle_mk_zero_mem_distTriang`, since
   `q F` is an isomorphism and `Lb^*` preserves zero morphisms.

The conclusion is a lift on the inputs `F ↦ F|η₀` by the functor
`F ↦ 𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞'`. The natural isomorphism `gmFourierShiftedDualInfinityIso`
carries it to a lift by `F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'` (`IsLocalFourierLisseLift.ofIso`), which is the
conclusion of `LocalFourierZeroInfinityGlobalStatement`.
