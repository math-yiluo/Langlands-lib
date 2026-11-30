import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle
import Langlands.Correspondence.Laumon.TraitNearbyModelAffine
import Langlands.Tactic.ExactModProofsReducible

/-!
# Proper exchange of vanishing cycles with finite coefficients

This module proves `VanishingCyclesFiniteProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`). The morphism of vanishing-cycles triangles
with the prescribed first two components is `exists_vanishingCyclesProperExchange` (module
`Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`). Its first component is
the base change morphism of the square of special fibres, invertible by proper base change with
finite coefficients (`ProEtale.CondensedRing.isIso_baseChangeMap_app_of_isProper_finiteCoefficient`
in weil-conjectures, read in mate form through `Adjunction.exchangeRight_eq_mateEquiv`). Its second
component is the pushforward exchange of nearby cycles, invertible by
`NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient`
(weil-conjectures), which needs the generic inclusion of the trait model to be quasi-compact and
quasi-separated (`isAffineHom_traitNearbyModel_j`). The third component is then invertible by
`isIso_hom₃_of_vanishingCyclesProperExchange`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- Proper base change at the special fibres of the trait models of two strict charts, with finite
coefficients, in mate form. -/
theorem isIso_mateEquiv_traitNearbyModel_finiteCoefficient
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] {k : Type u} [Field k] {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    [IsProper a] {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι₁ f₁))))
    (hK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
      ((finiteCoefficientDerivedEquivalence _ T).functor.obj K)) :
    IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T)
      a) (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) a')
      (pullbackSquareComparison (Profinite.continuousMapRingObj T) hi.toCommSq).hom).app K) := by
  have e : CondensedRing.baseChangeMap (Profinite.continuousMapRingObj T) hi.toCommSq =
      mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) a)
        (derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) a')
        (pullbackSquareComparison (Profinite.continuousMapRingObj T) hi.toCommSq).hom :=
    Adjunction.exchangeRight_eq_mateEquiv _ _ _
  rw [← e]
  have : @IsProper (traitNearbyModel ι₁ f₁).total (strictChart ι₂ f₂) a := ‹IsProper a›
  exact isIso_baseChangeMap_app_of_isProper_finiteCoefficient T hi K hK

/-- The pushforward exchange of nearby cycles of a proper morphism of trait models of strict charts
with cartesian special and generic squares is invertible, with finite coefficients, at every
complex bounded below of étale origin. -/
theorem isIso_pushforwardExchange_app_traitNearbyModel_finiteCoefficient
    (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] {k : Type u} [Field k] {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    {ι₁ : A₁ →+* endStrictRing k} {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}}
    {f₁ : X₁ ⟶ Spec (.of A₁)} {f₂ : X₂ ⟶ Spec (.of A₂)} {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂}
    [IsProper a] {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
    (φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a') (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) (strictChart ι₁ f₁))))
    (hK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
      ((finiteCoefficientDerivedEquivalence _ T).functor.obj K)) :
    IsIso ((φ.pushforwardExchange (Profinite.continuousMapRingObj T)).app K) := by
  have : IsProper φ.total := by rw [hφ]; exact ‹IsProper a›
  have hi' : IsPullback (traitNearbyModel ι₁ f₁).i a' φ.total (traitNearbyModel ι₂ f₂).i := by
    rw [hφ]; exact hi
  exact NearbyCyclesModel.Hom.isIso_pushforwardExchange_app_of_isProper_finiteCoefficient T φ hi'
    hε K hK

/-- Proper exchange of vanishing cycles with finite coefficients on the strict charts: the morphism
of vanishing-cycles triangles with the prescribed first two components exists, and its three
components are invertible. -/
theorem vanishingCyclesFiniteProperExchange :
    VanishingCyclesFiniteProperExchangeStatement.{u} := by
  intro T _ _ _ _ _ k _ A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ a _ a' φ hφ hi hε K hK
  obtain ⟨θ, h₁, h₂⟩ :=
    exists_vanishingCyclesProperExchange (Profinite.continuousMapRingObj T) φ hφ hi.toCommSq K
  have h₁' : θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction
      (Profinite.continuousMapRingObj T) a) (derivedUpperStarLowerStarAdjunction
      (Profinite.continuousMapRingObj T) a') (pullbackSquareComparison
      (Profinite.continuousMapRingObj T) hi.toCommSq).hom).app K := by
    exact_mod_proofs_reducible h₁
  have h₂' : θ.hom₂ = (φ.pushforwardExchange (Profinite.continuousMapRingObj T)).app K := by
    exact_mod_proofs_reducible h₂
  have i₁ : IsIso θ.hom₁ := by
    rw [h₁']
    exact isIso_mateEquiv_traitNearbyModel_finiteCoefficient T hi K hK
  have i₂ : IsIso θ.hom₂ := by
    rw [h₂']
    exact isIso_pushforwardExchange_app_traitNearbyModel_finiteCoefficient T φ hφ hi hε K hK
  refine ⟨θ, ?_, ?_, i₁, i₂, isIso_hom₃_of_vanishingCyclesProperExchange _ K θ i₁ i₂⟩
  · exact_mod_proofs_reducible h₁
  · exact_mod_proofs_reducible h₂

end Langlands.Henniart.Laumon
