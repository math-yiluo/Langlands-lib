import Langlands.Correspondence.Laumon.VanishingBaseLineCoefficientTwist
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-!
# Coefficient change of the twists of vanishing cycles by complexes from the base

For a chart over the end trait, the twists `vanishingBaseLineTwist` of the vanishing cycles by
dualizable complexes from the base field commute with the derived extension of scalars along a
map of coefficient rings `a : Λ ⟶ Λ'`, for the maps on vanishing cycles transported from the
cones of specialization with the coefficient comparisons `chartConeCoefficient`
(`isVanishingBaseLineTwistCoefficient_chart`). This is the coefficient clause
`IsVanishingBaseLineTwistCoefficient` of `IsVanishingBaseLineSystem`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone Langlands.DerivedTensorCone

/-- In a monoidal category, if `u ≫ v = w` and `u₀ ≫ v₀ = w₀`, then an identity
`m ≫ n ≫ (w ⊗ s) = w₀ ≫ t` gives `m ≫ n ≫ ((u ≫ v) ⊗ s) = u₀ ≫ v₀ ≫ t`. -/
theorem comp_comp_tensorHom_eq_of_comp_eq {D : Type*} [Category D] [MonoidalCategory D]
    {X₀ X₁ P Q R Y Y' Z₁ Z₂ : D} {m : X₀ ⟶ X₁} {n : X₁ ⟶ P ⊗ Y} {u : P ⟶ Q} {v : Q ⟶ R}
    {w : P ⟶ R} {s : Y ⟶ Y'} {u₀ : X₀ ⟶ Z₁} {v₀ : Z₁ ⟶ Z₂} {w₀ : X₀ ⟶ Z₂}
    {t : Z₂ ⟶ R ⊗ Y'} (h : u ≫ v = w) (h₀ : u₀ ≫ v₀ = w₀)
    (H : m ≫ n ≫ (w ⊗ₘ s) = w₀ ≫ t) :
    m ≫ n ≫ ((u ≫ v) ⊗ₘ s) = u₀ ≫ v₀ ≫ t := by
  rw [h, reassoc_of% h₀]
  exact H

section Coefficient

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

set_option maxHeartbeats 1000000 in
/-- **The twists of vanishing cycles commute with coefficient changes.** For dualizable `W` and
`W'` on the strict chart, the twists `vanishingBaseLineTwist` for `(B, W₀)` with coefficients `Λ`
and for `(T_a B, T_a W₀)` with coefficients `Λ'` satisfy the coefficient compatibility
`IsVanishingBaseLineTwistCoefficient` for the system of maps transported from the cones of
specialization with the coefficient comparisons `chartConeCoefficient`. -/
theorem isVanishingBaseLineTwistCoefficient_chart
    (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (hW : IsDualizable (strictBaseLine f Λ W₀))
    (hW' : IsDualizable (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsVanishingBaseLineTwistCoefficient f a W₀
      (chartConeSystem (ι := endStrictRingHom k) f h
        (fun a _ K => chartConeCoefficient f h a K)).toMaps B
      (vanishingBaseLineTwist f Λ h W₀ B)
      (vanishingBaseLineTwist f Λ' h (baseLineCoefficientChange a W₀)
        ((L(Mod.extendScalars (coefficientMap a X))).obj B)) := by
  have := weaklyEtale_traitNearbyModel_j h (endStrictRingHom k) f
  have h₁ := Langlands.CategoryTheory.FunctorialCone.transportHom_comp_transportMap
    (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
    (chartSpecializationCone Λ' f h)
    (chartVanishingTriangle_distinguished Λ' (ι := endStrictRingHom k) f)
    L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))
    (chartConeCoefficient f h a (strictChartPullback Λ (endStrictRingHom k) f B))
    ((derivedUpperStarExtendScalarsIso a
      (strictChartProjection (endStrictRingHom k) f)).hom.app B)
  have h₀ := Langlands.CategoryTheory.FunctorialCone.transportHom_comp_transportMap
    (chartSpecializationCone Λ f h)
    (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
    (chartSpecializationCone Λ' f h)
    (chartVanishingTriangle_distinguished Λ' (ι := endStrictRingHom k) f)
    L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))
    (chartConeCoefficient f h a
      (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)))
    ((derivedUpperStarExtendScalarsIso a
        (strictChartProjection (endStrictRingHom k) f)).hom.app (B ⊗ chartBaseLine f Λ W₀) ≫
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
        (((derivedExtendScalarsTensorIso a X).hom.app B).app (chartBaseLine f Λ W₀) ≫
          (L(Mod.extendScalars (coefficientMap a X))).obj B ◁
            (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))
  have H := tensorTwist_coefficient_of_eq f a W₀ h (by kexact hW) (by kexact hW') B rfl rfl
  delta IsVanishingBaseLineTwistCoefficient baseLineInputCoefficientIso
    specialBaseLineCoefficientIso strictBaseLineCoefficientIso chartBaseLineCoefficientIso
  unfold_functor_obj at h₁ h₀ H ⊢
  hkapply @comp_comp_tensorHom_eq_of_comp_eq using h₁, h₀, H

end Coefficient

end Langlands.Henniart.Laumon
