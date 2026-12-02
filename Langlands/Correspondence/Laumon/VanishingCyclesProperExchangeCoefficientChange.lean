import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeConsequences

/-!
# Changes of coefficients of proper exchanges

The propositions in this module express the one-step and two-step conclusions of
`VanishingCyclesProperExchangeConsequences` using the derived extension of scalars and the
morphism type of a proper exchange of vanishing-cycles triangles. The criterion for each
change uses the direct-image comparison on the chart and on the target chart’s generic
fibre. Pullback to the generic fibre of the target chart preserves a lower cohomological
bound after direct image.
-/

set_option maxHeartbeats 400000

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- Derived category of pro-étale modules with condensed coefficients on a scheme. -/
abbrev ChartCoefficientComplexes (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :=
  DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X))

variable {Λ Λ' Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ'']

variable {k : Type u} [Field k]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing k}
  {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)}

/-- Morphisms of triangles from the vanishing cycles of the pushforward to the pushforward
of the vanishing cycles. -/
abbrev ProperExchangeTriangleHom (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    (a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂)
    (K : ChartCoefficientComplexes Λ (strictChart ι₁ f₁)) :=
  chartVanishingTriangle Λ f₂ (R((a)_*⟦Λ⟧).obj K) ⟶
    (R((a')_*⟦Λ⟧)).mapTriangle.obj (chartVanishingTriangle Λ f₁ K)

variable {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
  (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a')
  (sq : CommSq (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
  (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂)
  {K : ChartCoefficientComplexes Λ (strictChart ι₁ f₁)} (θ : ProperExchangeTriangleHom Λ a a' K)
  (α : Λ ⟶ Λ') [IsMonHom α] (β : Λ' ⟶ Λ'') [IsMonHom β]

/-- The exchange at `K` has an exchange after extending scalars along `α`, with compatible
third components. -/
def HasProperExchangeCoefficientChange : Prop :=
    ∃ θ' : chartVanishingTriangle Λ' f₂ (R((a)_*⟦Λ'⟧).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)) ⟶
        (R((a')_*⟦Λ'⟧)).mapTriangle.obj (chartVanishingTriangle Λ' f₁
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)),
      IsVanishingCyclesProperExchange Λ' φ sq
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K) θ' ∧
        IsProperExchangeCoefficientCompatible α S₁ S₂ a a' K θ.hom₃ θ'.hom₃

/-- Two successive extensions of scalars admit exchanges with compatible third components,
ending in a componentwise invertible exchange. -/
def HasProperExchangeCoefficientChange₂ : Prop :=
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
            IsIso θ''.hom₁ ∧ IsIso θ''.hom₂ ∧ IsIso θ''.hom₃

/-- Invertibility of the direct-image comparisons at the input complex and its generic
pullback suffices for coefficient change of the proper exchange. -/
theorem hasProperExchangeCoefficientChange_of_isIso_app
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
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
    (hαj : IsIso ((derivedUpperStarExtendScalarsPushHom α (traitNearbyModel ι₂ f₂).j).app
      (L(((traitNearbyModel ι₂ f₂).ε)^*⟦Λ⟧).obj (R((a)_*⟦Λ⟧).obj K)))) :
    HasProperExchangeCoefficientChange φ sq S₁ S₂ θ α := by
  have hα₂ := isIso_chartNearbyCyclesCoefficientMap_of_isIso Λ α f₂ (R((a)_*⟦Λ⟧).obj K)
    (by cast_proofs hαj)
  have H := exists_vanishingTriangle_properExchange_coefficientChange Λ h α φ hφ sq S₁ S₂ hS₁ hS₂ K θ
    (by cast_proofs hθ) (by cast_proofs hα₁) (by cast_proofs hα₂)
  unfold HasProperExchangeCoefficientChange
  cast_proofs H

/-- The direct-image comparisons can be supplied as natural isomorphisms. -/
theorem hasProperExchangeCoefficientChange_of_isIso
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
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
    (hαa : IsIso (derivedUpperStarExtendScalarsPushHom α a))
    (hαj : IsIso (derivedUpperStarExtendScalarsPushHom α (traitNearbyModel ι₂ f₂).j)) :
    HasProperExchangeCoefficientChange φ sq S₁ S₂ θ α := by
  have hα₁ := NatIso.isIso_app_of_isIso (derivedUpperStarExtendScalarsPushHom α a) K
  have hj := NatIso.isIso_app_of_isIso
    (derivedUpperStarExtendScalarsPushHom α (traitNearbyModel ι₂ f₂).j)
    (L(((traitNearbyModel ι₂ f₂).ε)^*⟦Λ⟧).obj (R((a)_*⟦Λ⟧).obj K))
  exact hasProperExchangeCoefficientChange_of_isIso_app Λ h α φ hφ sq S₁ S₂ hS₁ hS₂ K θ
    hθ hα₁ hj

/-- At the source of the generic nearby-cycle pushforward, pullback of a direct image
preserves a given lower bound. -/
theorem isGE_genericPullPush (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂)
    (K : ChartCoefficientComplexes Λ (strictChart ι₁ f₁)) (n : ℤ) [K.IsGE n] :
    ((L(((traitNearbyModel ι₂ f₂).ε)^*⟦Λ⟧)).obj ((R((a)_*⟦Λ⟧)).obj K)).IsGE n := by
  have : ((R((a)_*⟦Λ⟧)).obj K).IsGE n := ((a)_*⟦Λ⟧).isGE_rightDerivedFunctor_obj K n
  exact isGE_leftDerivedUpperStar_obj _ _ _ n

/-- Two consecutive changes of coefficients of a proper exchange, using invertible
direct-image comparisons at the relevant complexes and invertible first and second
components at the final coefficients. -/
theorem hasProperExchangeCoefficientChange₂_of_isIso_app
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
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
    (hαj : IsIso ((derivedUpperStarExtendScalarsPushHom α (traitNearbyModel ι₂ f₂).j).app
      (L(((traitNearbyModel ι₂ f₂).ε)^*⟦Λ⟧).obj (R((a)_*⟦Λ⟧).obj K))))
    (hβ₁ : IsIso ((derivedUpperStarExtendScalarsPushHom β a).app
      ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)))
    (hβj : IsIso ((derivedUpperStarExtendScalarsPushHom β (traitNearbyModel ι₂ f₂).j).app
      (L(((traitNearbyModel ι₂ f₂).ε)^*⟦Λ'⟧).obj (R((a)_*⟦Λ'⟧).obj
        ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)))))
    (hiso : IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction Λ'' a)
        (derivedUpperStarLowerStarAdjunction Λ'' a') (pullbackSquareComparison Λ'' sq).hom).app
          ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
            ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))) ∧
      IsIso ((φ.pushforwardExchange Λ'').app
        ((L(Mod.extendScalars (coefficientMap β (strictChart ι₁ f₁)))).obj
          ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K)))) :
    HasProperExchangeCoefficientChange₂ φ sq S₁ S₂ θ α β := by
  have hα₂ := isIso_chartNearbyCyclesCoefficientMap_of_isIso Λ α f₂ (R((a)_*⟦Λ⟧).obj K)
    (by cast_proofs hαj)
  have hβ₂ := isIso_chartNearbyCyclesCoefficientMap_of_isIso Λ' β f₂ (R((a)_*⟦Λ'⟧).obj
        ((L(Mod.extendScalars (coefficientMap α (strictChart ι₁ f₁)))).obj K))
    (by cast_proofs hβj)
  have H := exists_vanishingTriangle_properExchange_coefficientChange₂ Λ h α β φ hφ sq S₁ S₂ hS₁ hS₂ K θ
    (by cast_proofs hθ) (by cast_proofs hα₁) (by cast_proofs hα₂) (by cast_proofs hβ₁)
    (by cast_proofs hβ₂) (by cast_proofs hiso)
  unfold HasProperExchangeCoefficientChange₂
  cast_proofs H

end Langlands.Henniart.Laumon
