# Consequences of the proper exchange of vanishing cycles for arbitrary coefficients

Module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences`, namespace
`Langlands.Henniart.Laumon`. It imports `VanishingCycles`, `VanishingCyclesProperExchangeTriangle` and
`NearbyCycleCoefficientsCommon`. It holds statements for an
arbitrary commutative condensed coefficient ring `Λ`. Several of them take the Library statement
`VanishingCyclesProperExchangeStatement` as a hypothesis `h`. This module does not prove that
statement.

## Notation

`Λ` is a commutative condensed ring (`Sheaf (coherentTopology Profinite) Ab` with `MonObj`,
`IsCommMonObj`). The data come from `Langlands.Correspondence.Laumon.VanishingCycles`. There are
two charts `f₁ : X₁ ⟶ Spec A₁`, `f₂ : X₂ ⟶ Spec A₂` over the same strict target. `a` is a
morphism of their strict charts and `a'` a morphism of their special fibres. `φ` is a morphism
of their nearby-cycles models over `a`, `a'`. `sq` is the commutative special-fibre square
`i₁ ≫ a = a' ≫ i₂`. `K` is a complex on `X₁^nr`.

- `β` is the component at `K` of the mate of `(pullbackSquareComparison Λ sq).hom` under the
  adjunctions `La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*`. This is the base change map
  `Li₂^* Ra_* K ⟶ Ra'_* Li₁^* K`.
- `χ` is `(φ.pushforwardExchange Λ).app K`, the pushforward exchange of nearby cycles.
- A proper exchange of triangles at `K` is a morphism `θ` from `chartVanishingTriangle Λ f₂
  (Ra_* K)` to `Ra'_*` of `chartVanishingTriangle Λ f₁ K` with `θ.hom₁ = β` and `θ.hom₂ = χ`
  (`IsVanishingCyclesProperExchange`).
- For a coefficient change `α : Λ ⟶ Λ'`, `T_α` is the derived extension of scalars.
  `ρ_a = (derivedUpperStarExtendScalarsPushHom α a).app K : T_α Ra_* K ⟶ Ra_* T_α K` is the
  direct-image comparison.

## Statements

- `MateEquivAppIsIso adj₁ adj₂ α K` (definition, `Prop`). This is
  `IsIso ((mateEquiv adj₁ adj₂ α).app K)`, for adjunctions `adj₁ : L₁ ⊣ R₁`, `adj₂ : L₂ ⊣ R₂`
  and a square `α : TwoSquare G L₁ L₂ H`.
- `mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap`. For a commutative square
  `sq : g' ≫ p = p' ≫ g` of schemes, if weil-conjectures' `baseChangeMap Λ sq` is invertible at
  `K`, then `MateEquivAppIsIso` holds for the mate of `(pullbackSquareComparison Λ sq).hom` at
  `K`.
- `isIso_hom₃_of_vanishingCyclesProperExchange`. Let `θ` be a morphism from the vanishing-cycles
  triangle of `Ra_* K` to `Ra'_*` of the vanishing-cycles triangle of `K`. If `θ.hom₁` and
  `θ.hom₂` are invertible, so is `θ.hom₃`.
- `exists_vanishingTriangle_properExchange_of_isIso`. Assume `h` and `φ.total = a`. If `β` and
  `χ` are invertible at `K`, there is a morphism of triangles `θ` with `θ.hom₁ = β`,
  `θ.hom₂ = χ`, and all three components invertible.
- `isIso_of_isVanishingCyclesProperExchange`. If `θ` is a proper exchange of triangles at `K` and
  `β` and `χ` are invertible, then all three components of `θ` are invertible.
- `exists_vanishingTriangle_properExchange_coefficientChange`. This is the fourth part of `h` in
  the form used here. Assume `h` and `φ.total = a`. Let `S₁`, `S₂` be systems of maps on the
  vanishing cycles of the two charts (`VanishingCyclesMaps.IsSystem`), `α : Λ ⟶ Λ'` a
  coefficient change, and `θ` a proper exchange of triangles at `K`. If `ρ_a` and the
  coefficient comparison `chartNearbyCyclesCoefficientMap f₂ α (Ra_* K)` are invertible, there
  is a proper exchange `θ'` at `T_α K` with coefficients `Λ'`. Its third component corresponds
  to `θ.hom₃` (`IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃`).
- `exists_vanishingTriangle_properExchange_coefficientChange₂`. Take two successive coefficient
  changes `α : Λ ⟶ Λ'` and `β : Λ' ⟶ Λ''`, with the hypotheses of the previous statement for `α`
  at `K` and for `β` at `T_α K`. Assume also that `β` and `χ` with coefficients `Λ''` are
  invertible at `T_β T_α K`. Then there are proper exchanges `θ'` at `T_α K` and `θ''` at
  `T_β T_α K`, with corresponding third components. All three components of `θ''` are
  invertible.
- `isIso_chartNearbyCyclesCoefficientMap_of_isIso`. For a chart `f` and `α : Λ ⟶ Λ'`, the
  coefficient comparison `chartNearbyCyclesCoefficientMap f α K` is invertible if the
  direct-image comparison `derivedUpperStarExtendScalarsPushHom α j` along the generic inclusion
  `j` of `traitNearbyModel ι f` is invertible at `Lε^* K`.

## Proofs

`mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap`. weil-conjectures'
`baseChangeMap_eq_exchangeRight`
(`SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl`) writes `baseChangeMap`
as `Adjunction.exchangeRight`. `Adjunction.exchangeRight_eq_mateEquiv`
(`CategoryTheory.Adjunction.ExchangeRightPaste`) identifies that with the mate.

`isIso_hom₃_of_vanishingCyclesProperExchange`. Both triangles are distinguished: the vanishing-cycles
triangles are chosen cocone triangles (`chosenCoconeTriangle_distinguished`), and `Ra'_*` is a
triangulated functor. Mathlib's `Pretriangulated.isIso₃_of_isIso₁₂` concludes.

`exists_vanishingTriangle_properExchange_of_isIso`. The first part of `h`, applied to `Λ`, gives
`θ` with `θ.hom₁ = β`, `θ.hom₂ = χ`, and `IsIso θ.hom₁ → IsIso θ.hom₂ → IsIso θ.hom₃`. Rewriting
with the two equations gives the first two invertibilities. The implication gives the third.

`isIso_of_isVanishingCyclesProperExchange`. Unfold `IsVanishingCyclesProperExchange`, rewrite,
and apply `isIso_hom₃_of_vanishingCyclesProperExchange`.

`exists_vanishingTriangle_properExchange_coefficientChange` is the fourth part of `h`, applied to
`Λ`. `exists_vanishingTriangle_properExchange_coefficientChange₂` applies it twice, first to `α`
and then to `β` with `T_α K`. It then applies `isIso_of_isVanishingCyclesProperExchange` to
`θ''`.

`isIso_chartNearbyCyclesCoefficientMap_of_isIso`. By definition, the coefficient comparison of
`Ψ = Li^* Rj_* Lε^*` is a composite of three maps. The first is the pullback comparison of `i`
(`derivedUpperStarExtendScalarsIso`), an isomorphism. The second is `Li^*` of the direct-image
comparison of `j` at `Lε^* K`, invertible by hypothesis. The third is `Li^* Rj_*` of the
pullback comparison of `ε`, an isomorphism.

## Elaboration

As `Langlands.Correspondence.Laumon.ExtendScalarsPushComparison` does, the module removes the
weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric`, with which instance search does not find the ring
structure `MonObj (condensedRingObj Λ X)`. It also gives `HasDerivedCategory.ofIsGrothendieckAbelian`
local priority 20000. In `VanishingCyclesProperExchangeStatement` as stored in its own module,
some instance arguments are elaborated to different proofs than in a local restatement. These
are instances such as `HasWeakSheafify`, `IsMonoidal` and `IsGrothendieckAbelian` of the pro-étale
module categories. Using the statement's conclusions directly makes the kernel compare these
proofs inside large terms, and that check does not finish. Each conclusion of `h` is therefore
converted to the local restatement with weil-conjectures' tactic `cast_proofs`
(`WeilConjectures.Tactic.ExactModProofs`), which casts along proof irrelevance one differing
proof at a time. `MateEquivAppIsIso` gives the invertibility of a mate component a form that
`cast_proofs` can compare argument by argument when it is transported from one elaboration of a
coefficient ring to another.

## Provenance

The proper exchange of vanishing cycles is SGA 7 XIII (2.1.7.1), p. 101, as recorded for
`VanishingCyclesProperExchangeStatement` in `Langlands/Correspondence/Laumon/VanishingCycles.md`.
The statements here are internal consequences of the statement, with their source in its parts 1
and 4. For each declaration, `#print axioms` reports `[propext, Classical.choice, Quot.sound]`.
