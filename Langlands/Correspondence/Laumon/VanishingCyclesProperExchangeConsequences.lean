import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon

/-!
# Consequences of the proper exchange of vanishing cycles for arbitrary coefficients

Let `Λ` be a commutative condensed ring, and let `φ` be a morphism of the nearby-cycles models of
two strict charts over `a : X₁^nr ⟶ X₂^nr` and `a' : X₁^nr_s̄ ⟶ X₂^nr_s̄`, with `φ.total = a`
and commutative special-fibre square `sq`. This module draws, for every `Λ`, consequences of the
statement `VanishingCyclesProperExchangeStatement`, taken as a hypothesis:

- `exists_vanishingTriangle_properExchange_of_isIso` (from its first part): if the base change
  morphism `β = Li₂^* Ra_* ⟶ Ra'_* Li₁^*` of `sq` and the pushforward exchange `χ` of nearby
  cycles are invertible at `K`, there is a morphism `θ` from the vanishing-cycles triangle of
  `Ra_* K` to `Ra'_*` of the vanishing-cycles triangle of `K` with components `β`, `χ` and an
  invertible third component.
- `exists_vanishingTriangle_properExchange_coefficientChange` (its fourth part) and
  `exists_vanishingTriangle_properExchange_coefficientChange₂` (two successive coefficient
  changes `α : Λ ⟶ Λ'`, `β : Λ' ⟶ Λ''`, with the invertibility of the last exchange).

For a morphism of vanishing-cycles triangles, `isIso_hom₃_of_vanishingCyclesProperExchange`
in `VanishingCyclesProperExchangeTriangle` gives invertibility of the third component from
invertibility of the first two. Thus `isIso_of_isVanishingCyclesProperExchange` gives the
invertibility of all three components of a proper exchange when `β` and `χ` are invertible.
`mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap` identifies the mate of the
pullback square comparison with `baseChangeMap`. `isIso_chartNearbyCyclesCoefficientMap_of_isIso`
gives invertibility of the coefficient comparison at `K` when the direct-image comparison along
the generic inclusion is invertible at `Lε^* K`.

The definition `MateEquivAppIsIso` names the proposition `IsIso ((mateEquiv adj₁ adj₂ α).app K)`;
it is used as an intermediate statement when transporting this proposition between coefficient
rings.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

section General

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ in
/-- The component at `K` of the mate `mateEquiv adj₁ adj₂ α` of a square `α` is an isomorphism.
This is `IsIso ((mateEquiv adj₁ adj₂ α).app K)`, as a definition: comparing two statements of this
form then starts with the adjunctions, the square and the object, rather than with the unfolded
components. -/
def MateEquivAppIsIso {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D}
    {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (K : D) : Prop :=
  IsIso ((mateEquiv adj₁ adj₂ α).app K)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The mate of the pullback square comparison of a commutative square of schemes is invertible
at `K` as soon as the base change morphism `baseChangeMap` of the square is: the two are equal
(`ProEtale.CondensedRing.baseChangeMap_eq_exchangeRight`,
`CategoryTheory.Adjunction.exchangeRight_eq_mateEquiv`). -/
theorem mateEquivAppIsIso_pullbackSquareComparison_of_isIso_baseChangeMap
    {X Y X' Y' : Scheme.{u}} {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : CommSq g' p' p g)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (h : IsIso ((baseChangeMap Λ sq).app K)) :
    MateEquivAppIsIso (derivedUpperStarLowerStarAdjunction Λ p)
      (derivedUpperStarLowerStarAdjunction Λ p') (pullbackSquareComparison Λ sq).hom K := by
  unfold MateEquivAppIsIso
  rw [baseChangeMap_eq_exchangeRight, Adjunction.exchangeRight_eq_mateEquiv] at h
  cast_proofs h

variable {k : Type u} [Field k]

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Invertible proper exchange of triangles**, from the first part of
`VanishingCyclesProperExchangeStatement`: when the base change morphism of the special-fibre
square and the pushforward exchange of nearby cycles are invertible at `K`, there is a morphism of
vanishing-cycles triangles with these two components, and all its components are invertible. -/
theorem exists_vanishingTriangle_properExchange_of_isIso
    (h : VanishingCyclesProperExchangeStatement.{u}) {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (h₁ : IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K))
    (h₂ : IsIso ((φ.pushforwardExchange Λ).app K)) :
    ∃ θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
        (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K),
      θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
          (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
        θ.hom₂ = (φ.pushforwardExchange Λ).app K ∧
        IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  have H := (h Λ k).1 A₁ A₂ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ hφ sq K
  have H' : ∃ θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
        (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K),
      θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
          (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
        θ.hom₂ = (φ.pushforwardExchange Λ).app K ∧
        (IsIso θ.hom₁ → IsIso θ.hom₂ → IsIso θ.hom₃) := by
    cast_proofs H
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := H'
  have h₁' : IsIso θ.hom₁ := by rw [hθ₁]; exact h₁
  have h₂' : IsIso θ.hom₂ := by rw [hθ₂]; exact h₂
  exact ⟨θ, hθ₁, hθ₂, h₁', h₂', hθ₃ h₁' h₂'⟩

set_option maxHeartbeats 400000 in
-- the derived categories of module objects are slow to elaborate
/-- A proper exchange of triangles has invertible components as soon as the base change morphism
of the special-fibre square and the pushforward exchange of nearby cycles are invertible at `K`;
the third component by `isIso_hom₃_of_vanishingCyclesProperExchange`. -/
theorem isIso_of_isVanishingCyclesProperExchange {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a')
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K))
    (hθ : IsVanishingCyclesProperExchange Λ φ sq K θ)
    (h₁ : IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
      (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K))
    (h₂ : IsIso ((φ.pushforwardExchange Λ).app K)) :
    IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  unfold IsVanishingCyclesProperExchange at hθ
  have hθ' : θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction Λ a)
        (derivedUpperStarLowerStarAdjunction Λ a') (pullbackSquareComparison Λ sq).hom).app K ∧
      θ.hom₂ = (φ.pushforwardExchange Λ).app K := by
    cast_proofs hθ
  have h₁' : IsIso θ.hom₁ := by rw [hθ'.1]; exact h₁
  have h₂' : IsIso θ.hom₂ := by rw [hθ'.2]; exact h₂
  exact ⟨h₁', h₂', isIso_hom₃_of_vanishingCyclesProperExchange Λ K θ h₁' h₂'⟩

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Change of coefficients of a proper exchange of triangles**, the fourth part of
`VanishingCyclesProperExchangeStatement`: a proper exchange of triangles `θ` with coefficients `Λ`
has a proper exchange `θ'` with coefficients `Λ'` at `T_α K` whose third component corresponds to
that of `θ`, when the comparisons of `Ra_*` and of the nearby cycles of `Ra_* K` with the change
of coefficients `α` are invertible. -/
theorem exists_vanishingTriangle_properExchange_coefficientChange
    (h : VanishingCyclesProperExchangeStatement.{u})
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (α : Λ ⟶ Λ') [IsMonHom α] {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂)
    (hS₁ : S₁.IsSystem) (hS₂ : S₂.IsSystem)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K))
    (hθ : IsVanishingCyclesProperExchange Λ φ sq K θ)
    (hα₁ : IsIso ((derivedUpperStarExtendScalarsPushHom α a).app K))
    (hα₂ : IsIso (chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K))) :
    ∃ θ' : chartVanishingTriangle Λ' f₂ (R((a)_*⟦Λ'⟧).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
        (R((a')_*⟦Λ'⟧)).mapTriangle.obj (chartVanishingTriangle Λ' f₁
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)),
      IsVanishingCyclesProperExchange Λ' φ sq
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) θ' ∧
        IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃ := by
  have H := (h Λ k).2.2.2 Λ' α A₁ A₂ ι₁ ι₂ X₁ X₂ f₁ f₂ a a' φ hφ sq S₁ S₂ hS₁ hS₂
    K θ (by cast_proofs hθ) (by cast_proofs hα₁) (by cast_proofs hα₂)
  cast_proofs H

set_option maxHeartbeats 800000 in
-- the derived categories of module objects are slow to elaborate
/-- **Two successive changes of coefficients of a proper exchange of triangles**: a proper
exchange of triangles `θ` with coefficients `Λ` has a proper exchange `θ'` with coefficients `Λ'`
at `T_α K`, and `θ'` one `θ''` with coefficients `Λ''` at `T_β (T_α K)`, with corresponding third
components, when the coefficient comparisons involved are invertible
(`exists_vanishingTriangle_properExchange_coefficientChange`); all components of `θ''` are
invertible when the base change morphism and the pushforward exchange with coefficients `Λ''` at
`T_β (T_α K)` are (`isIso_of_isVanishingCyclesProperExchange`). -/
theorem exists_vanishingTriangle_properExchange_coefficientChange₂
    (h : VanishingCyclesProperExchangeStatement.{u})
    {Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    [MonObj Λ''] [IsCommMonObj Λ''] (α : Λ ⟶ Λ') [IsMonHom α] (β : Λ' ⟶ Λ'') [IsMonHom β]
    {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂)
    (hS₁ : S₁.IsSystem) (hS₂ : S₂.IsSystem)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1}) (condensedRingObj Λ (strictChart ι₁ f₁))))
    (θ : chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
      (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K))
    (hθ : IsVanishingCyclesProperExchange Λ φ sq K θ)
    (hα₁ : IsIso ((derivedUpperStarExtendScalarsPushHom α a).app K))
    (hα₂ : IsIso (chartNearbyCyclesCoefficientMap f₂ α (R((a)_*⟦Λ⟧).obj K)))
    (hβ₁ : IsIso ((derivedUpperStarExtendScalarsPushHom β a).app
      ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)))
    (hβ₂ : IsIso (chartNearbyCyclesCoefficientMap f₂ β (R((a)_*⟦Λ'⟧).obj
      ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))))
    (hiso : IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ'' a)
        (derivedUpperStarLowerStarAdjunction Λ'' a') (pullbackSquareComparison Λ'' sq).hom).app
          ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
            ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))) ∧
      IsIso ((φ.pushforwardExchange Λ'').app
        ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)))) :
    ∃ θ' : chartVanishingTriangle Λ' f₂ (R((a)_*⟦Λ'⟧).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
        (R((a')_*⟦Λ'⟧)).mapTriangle.obj (chartVanishingTriangle Λ' f₁
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)),
      IsVanishingCyclesProperExchange Λ' φ sq
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) θ' ∧
        IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃ ∧
        ∃ θ'' : chartVanishingTriangle Λ'' f₂ (R((a)_*⟦Λ''⟧).obj
              ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
                ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))) ⟶
            (R((a')_*⟦Λ''⟧)).mapTriangle.obj (chartVanishingTriangle Λ'' f₁
              ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
                ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))),
          IsVanishingCyclesProperExchange Λ'' φ sq
              ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
                ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) θ'' ∧
            IsProperExchangeCoefficientCompatible β S₁ S₂ a a'
              ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)
              θ'.hom₃ θ''.hom₃ ∧
            IsIso θ''.hom₁ ∧ IsIso θ''.hom₂ ∧ IsIso θ''.hom₃ := by
  obtain ⟨θ', hθ', hc'⟩ := exists_vanishingTriangle_properExchange_coefficientChange Λ h α φ hφ
    sq S₁ S₂ hS₁ hS₂ K θ hθ hα₁ hα₂
  obtain ⟨θ'', hθ'', hc''⟩ := exists_vanishingTriangle_properExchange_coefficientChange Λ' h β φ hφ
    sq S₁ S₂ hS₁ hS₂ _ θ' hθ' hβ₁ hβ₂
  exact ⟨θ', hθ', hc', θ'', hθ'', hc'',
    isIso_of_isVanishingCyclesProperExchange Λ'' φ sq _ θ'' hθ'' hiso.1 hiso.2⟩

variable {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
  (α : Λ ⟶ Λ') [IsMonHom α] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The coefficient comparison of nearby cycles on a strict chart is invertible at `K` once the
direct-image comparison along the generic inclusion `j` is invertible at `Lε^* K`: its other two
factors are pullback comparisons. -/
theorem isIso_chartNearbyCyclesCoefficientMap_of_isIso
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (h : IsIso ((derivedUpperStarExtendScalarsPushHom α (traitNearbyModel ι f).j).app
      (L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj K))) :
    IsIso (chartNearbyCyclesCoefficientMap f α K) := by
  unfold chartNearbyCyclesCoefficientMap
  exact IsIso.comp_isIso'
    (Iso.isIso_hom ((derivedUpperStarExtendScalarsIso α (traitNearbyModel ι f).i).app _))
    (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (Iso.isIso_hom (Functor.mapIso _ (Functor.mapIso _
        ((derivedUpperStarExtendScalarsIso α (traitNearbyModel ι f).ε).app _)))))

end General

end Langlands.Henniart.Laumon
