import Langlands.Correspondence.Laumon.FiniteFourierChartReductionStatement
import Langlands.Correspondence.Laumon.ProperCurveConstantFamily
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Curve
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedComplement

/-!
# Affine-line constant families

Extend the input complex by zero to the projective line, apply proper-curve specialization,
and restrict the resulting isomorphism to the standard affine open.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Specialization is invertible for the pullback of a bounded constructible complex to the
constant affine-line family over the end trait. -/
theorem affineLineConstantFamilySpecialization :
    AffineLineConstantFamilySpecializationStatement.{u} := by
  intro k _ _ ℓ _ hℓ κ _ _ _ Z g f h K
  let Λ := Profinite.padicAlgClRingObj ℓ
  let ι := endStrictRingHom κ
  let b := Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))
  let Y := fourierDualCompletion k
  let j := fourierDualChart k
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP κ (ringChar k) :=
    charP_of_injective_ringHom (algebraMap k κ).injective (ringChar k)
  have hℓκ : ringChar κ ≠ ℓ := ringChar.eq κ (ringChar k) ▸ hℓ.out
  let f' := pullback.snd Y.hom b
  let g' := pullback.fst Y.hom b
  have hp := IsPullback.of_hasPullback Y.hom b
  have : IsProper Y.hom := by
    change IsProper ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _)
    infer_instance
  have : Smooth Y.hom := by
    change Smooth ((ProjectiveLine (Spec (.of k)) ↘ Spec (.of k)) ≫ 𝟙 _)
    have := ProjectiveLine.smoothOfRelativeDimension_one (Spec (.of k))
    have := SmoothOfRelativeDimension.smooth 1 (ProjectiveLine (Spec (.of k)) ↘ Spec (.of k))
    infer_instance
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (ProjectiveLine (Spec (.of k))))
  let K' := (boundedConstructibleOpenImmersionLowerShriek Λ ℓ j).obj K
  obtain ⟨v, hv, hvg⟩ := exists_constantFamily_map h hp j.left j.w
  have : IsOpenImmersion v :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hvg.flip inferInstance
  let p := strictChartProjection ι f ≫ g
  let p' := strictChartProjection ι f' ≫ g'
  have hcomp : strictChartMap ι v hv ≫ p' = p ≫ j.left := by
    dsimp only [p, p']
    rw [← Category.assoc, strictChartMap_projection, Category.assoc, hvg.w, Category.assoc]
  have hsp := isIso_chartSpecialization_of_properCurve_constantFamily ι ℓ hℓκ
    (Y := Y) (topologicalKrullDim_projectiveLine_le_one k) hp K'
  have hs := (isIso_map_chartSpecialization_pullback_iff Λ ι v hv hcomp K'.obj).1
    (L((strictChartSpecialMap ι v hv)^*⟦Λ⟧).map_isIso _)
  let η := (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j).unit
  have hη : IsIso (η.app K) := NatIso.isIso_app_of_isIso _ _
  let e := L((p)^*⟦Λ⟧).mapIso ((boundedConstructible _).ι.mapIso (asIso (η.app K)))
  exact (isIso_chartSpecialization_iff_of_iso Λ f
    (e.symm ≪≫ (leftDerivedUpperStarComp Λ (strictChartProjection ι f) g).app K.obj)).1 hs

end Langlands.Henniart.Laumon
