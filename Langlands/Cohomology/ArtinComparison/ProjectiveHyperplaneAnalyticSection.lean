import Langlands.AlgebraicGeometry.ProjectiveSpace.HyperplaneSectionCokernel
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.Cohomology.ArtinComparison.ClosedImmersionModuleDirectImageReduction
import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedGeneration
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticTwist
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.StructureSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OpenBaseChange

/-! # The section defining an analytic projective hyperplane -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.ProjectiveSpace
open Stacks.Ample Stacks.AmpleProjectiveImmersion Stacks.ProjectiveCohomology

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "Poly" n => Langlands.AlgebraicGeometry.ProjectiveSpace ℂ n

private abbrev modelPushforward (n : ℕ) : (Poly n).Modules ⥤ (P n).left.Modules :=
  Scheme.Modules.pushforward (projModelIso ℂ n).hom

private def modelPullbackIso (n : ℕ) :
    modelPushforward n ≅ Scheme.Modules.pullback (projModelIso ℂ n).inv :=
  (Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction (projModelIso ℂ n).inv)
    (Stacks.AlgebraicGeometry.OpenBaseChange.pushforwardEquivalence (projModelIso ℂ n)).toAdjunction).symm

private abbrev modelAnalytification (n : ℕ) :=
  modelPushforward n ⋙ complexModuleAnalytification (P n)

set_option backward.isDefEq.respectTransparency false in
private def modelAnalytificationUnitIso (n : ℕ) :
    (modelAnalytification n).obj (SheafOfModules.unit (Poly n).ringCatSheaf) ≅
      SheafOfModules.unit (complexHolomorphicRings (P n)) :=
  (complexModuleAnalytification (P n)).mapIso
    ((modelPullbackIso n).app _ ≪≫ Scheme.Modules.pullbackUnitIso (projModelIso ℂ n).inv) ≪≫
  Stacks.PullbackAlgebra.pullbackUnitIso (complexAnalytificationMap (P n))

set_option backward.isDefEq.respectTransparency false in
private def modelAnalytificationTwistIso (n : ℕ) :
    (modelAnalytification n).obj
      (Stacks.ProjTwistSection.twistingModule (Langlands.AlgebraicGeometry.projectiveSpaceGrading ℂ n) 1) ≅
      complexProjectiveAnalyticTwistLine n 1 :=
  (complexModuleAnalytification (P n)).mapIso
    ((modelPullbackIso n).app _ ≪≫
      (nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv ℂ n 1
        (Stacks.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport ℂ n 1)).some.symm ≪≫
      (Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso
        n complexBasePoint.left 1).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism from the structure module to the analytic twist `𝒪(1)` defined by a linear form. -/
def complexProjectiveHyperplaneSection {n : ℕ} (c : Fin (n + 2) → ℂ) :
    SheafOfModules.unit (complexHolomorphicRings (P (n + 1))) ⟶
      complexProjectiveAnalyticTwistLine (n + 1) 1 :=
  (modelAnalytificationUnitIso (n + 1)).inv ≫
    (modelAnalytification (n + 1)).map (hyperplaneSectionHom c) ≫
    (modelAnalytificationTwistIso (n + 1)).hom

/-- If the analytic vanishing-germ comparison holds, the cokernel of an analytified linear
section is a direct image from its analytic hyperplane. -/
def ProjectiveHyperplaneAnalyticSectionCokernelStatement : Prop :=
  ClosedImmersionVanishingGermsStatement →
  ∀ (n : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)), c k ≠ 0 →
    (complexModulePushforward (complexProjectiveHyperplane c k)).essImage
      (cokernel (complexProjectiveHyperplaneSection c))

set_option backward.isDefEq.respectTransparency false in
private theorem modelCokernel_essImage {n : ℕ} (c : Fin (n + 2) → ℂ)
    (k : Fin (n + 2)) (hk : c k ≠ 0) :
    (Scheme.Modules.pushforward (complexProjectiveHyperplane c k).left).essImage
      ((modelPushforward (n + 1)).obj (cokernel (hyperplaneSectionHom c))) := by
  obtain ⟨N, ⟨e⟩⟩ := projectiveHyperplaneSectionCokernel ℂ n c k hk
  let j := hyperplaneEmbedding c k
  let i := (complexProjectiveHyperplane c k).left
  let f := (projModelIso ℂ n).hom
  let g := (projModelIso ℂ (n + 1)).hom
  have h : f ≫ i = j ≫ g := by
    change (projModelIso ℂ n).hom ≫ (projModelIso ℂ n).inv ≫ j ≫ g = _
    simp
  refine ⟨(modelPushforward n).obj N, ⟨?_⟩⟩
  exact (Scheme.Modules.pushforwardComp f i).app N ≪≫
    (Scheme.Modules.pushforwardCongr h).app N ≪≫
    (Scheme.Modules.pushforwardComp j g).symm.app N ≪≫ (modelPushforward (n + 1)).mapIso e

set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneAnalyticSectionCokernel :
    ProjectiveHyperplaneAnalyticSectionCokernelStatement := by
  intro hNS n c k hk
  let i := complexProjectiveHyperplane c k
  let N := (modelPushforward (n + 1)).obj (cokernel (hyperplaneSectionHom c))
  let a := complexModuleAnalytification (P (n + 1))
  have : Smooth (P n).hom := by
    change Smooth ((projectiveSpaceOver n complexBasePoint.left) ↘ complexBasePoint.left)
    infer_instance
  have : IsReduced (P n).left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      ℂ (P n).left (P n).hom
  have : LocallyOfFiniteType (P (n + 1)).hom := by
    change LocallyOfFiniteType ((projectiveSpaceOver (n + 1) complexBasePoint.left) ↘ complexBasePoint.left)
    infer_instance
  have hN := (Stacks.ClosedImmersion.pushforward_essImage_iff i.left N).mp (modelCokernel_essImage c k hk)
  have hess : (complexModulePushforward i).essImage (a.obj N) :=
    (complexModulePushforward_essImage_iff i (a.obj N)).mpr fun V b hb m =>
      complexAnalytification_smul_eq_zero_of_vanishingGerms hNS i N hN V b hb m
  have : (modelPushforward (n + 1)).IsEquivalence :=
    (Stacks.AlgebraicGeometry.OpenBaseChange.pushforwardEquivalence (projModelIso ℂ (n + 1))).isEquivalence_functor
  have : a.IsLeftAdjoint := (complexModuleAnalytificationAdjunction (P (n + 1))).isLeftAdjoint
  have : (complexModuleAnalytificationRightAdjoint (P (n + 1))).Additive := ⟨by intros; ext; rfl⟩
  have : a.Additive := (complexModuleAnalytificationAdjunction (P (n + 1))).left_adjoint_additive
  let e : a.obj N ≅ cokernel (complexProjectiveHyperplaneSection c) :=
    PreservesCokernel.iso (modelAnalytification (n + 1)) (hyperplaneSectionHom c) ≪≫
    cokernel.mapIso _ _ (modelAnalytificationUnitIso (n + 1)) (modelAnalytificationTwistIso (n + 1))
      (by simp [complexProjectiveHyperplaneSection])
  obtain ⟨M, ⟨d⟩⟩ := hess
  exact ⟨M, ⟨d ≪≫ e⟩⟩

end Langlands.Cohomology.ArtinComparison
