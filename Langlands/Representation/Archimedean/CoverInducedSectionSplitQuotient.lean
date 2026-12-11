import Langlands.Representation.Archimedean.CoverInducedCompactSplitQuotient

/-! # Equivariant sections for surjections of normalized inductions -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory Langlands.RealReductive
open scoped _root_.Topology

namespace Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (S P : ParabolicPair R) (hS : IsMinimalParabolicPair S)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (τ : S.coverM p →* (W →L[ℂ] W)) (hτ : ∀ m w, ‖τ m w‖ = ‖w‖)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V)) (hσ : ∀ m v, ‖σ m v‖ = ‖v‖)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local notation "K" => R.coverMaximalCompact p
local notation "X" => InducedFamilyCompactPicture p S τ
local notation "Y" => InducedFamilyCompactPicture p P σ

set_option maxHeartbeats 1500000 in
/-- Transport a compact-equivariant section to the normalized induced
sections at a minimal source parameter and at zero in the target. -/
def inducedSectionEquivariantRightInverse (ν : S.ComplexDual)
    (A : S.inducedSmooth p τ ν →ₗ[ℂ] P.inducedSmooth p σ 0)
    (hA : Continuous[coverInducedSectionTopology p S τ ν, coverInducedSectionTopology p P σ 0] A)
    (hAK : ∀ (k : K) F, A (S.inducedSectionLeftTranslate p τ ν k.val F) =
      P.inducedSectionLeftTranslate p σ 0 k.val (A F))
    (hSurj : Surjective A) :
    {L : P.inducedSmooth p σ 0 →ₗ[ℂ] S.inducedSmooth p τ ν //
      Continuous[coverInducedSectionTopology p P σ 0, coverInducedSectionTopology p S τ ν] L ∧
      RightInverse L A ∧ ∀ (k : K) F, L (P.inducedSectionLeftTranslate p σ 0 k.val F) =
        S.inducedSectionLeftTranslate p τ ν k.val (L F)} := by
  let eS := coverInducedCompactRestrictionEquiv p S hp τ
  let eP := coverInducedCompactRestrictionEquiv p P hp σ
  let toSource := (twistInducedSection p S τ hp hS 0 ν).comp eS.symm.toLinearMap
  let : TopologicalSpace ↥(S.inducedSmooth p τ 0) := coverInducedSectionTopology p S τ 0
  let : TopologicalSpace ↥(S.inducedSmooth p τ ν) := coverInducedSectionTopology p S τ ν
  let : TopologicalSpace ↥(P.inducedSmooth p σ 0) := coverInducedSectionTopology p P σ 0
  have hToSource : Continuous toSource :=
    (continuous_twistInducedSection p S τ hp hS 0 ν).comp
      (coverInducedCompactRestrictionHomeomorph p S hp τ).symm.continuous
  have hToTarget : Continuous eP :=
    (coverInducedCompactRestrictionHomeomorph p P hp σ).continuous
  have hres (x : X) : inducedCompactRestriction p S τ ν (toSource x) = x.toFun p S τ :=
    (inducedCompactRestriction_twist p S τ hp hS 0 ν (eS.symm x)).trans
      (LinearEquiv.ofInjective_symm_apply _
        (show LinearMap.range (inducedCompactRestriction p S τ 0) from x))
  have hToSourceSurj : Surjective toSource := by
    intro F
    refine ⟨eS (twistInducedSection p S τ hp hS ν 0 F), ?_⟩
    apply S.inducedCompactRestriction_injective p hp τ ν
    rw [hres]
    exact inducedCompactRestriction_twist p S τ hp hS ν 0 F
  have hSource (k : K) (x : X) :
      toSource (inducedFamilyCompactAction p S τ k x) =
        S.inducedSectionLeftTranslate p τ ν k.val (toSource x) := by
    apply S.inducedCompactRestriction_injective p hp τ ν
    funext l
    calc
      _ = inducedFamilyCompactAction p S τ k x l := congrFun (hres _) l
      _ = x (k⁻¹ * l) := rfl
      _ = _ := (congrFun (hres x) (k⁻¹ * l)).symm
  have hTarget (k : K) (F : P.inducedSmooth p σ 0) :
      eP (P.inducedSectionLeftTranslate p σ 0 k.val F) =
        inducedFamilyCompactAction p P σ k (eP F) := by
    apply Subtype.ext
    rfl
  let B : X →L[ℂ] Y :=
    ⟨eP.toLinearMap.comp (A.comp toSource), hToTarget.comp (hA.comp hToSource)⟩
  have hB (k : K) (x : X) : B (inducedFamilyCompactAction p S τ k x) =
      inducedFamilyCompactAction p P σ k (B x) := by
    change eP (A (toSource (inducedFamilyCompactAction p S τ k x))) =
      inducedFamilyCompactAction p P σ k (eP (A (toSource x)))
    rw [hSource, hAK, hTarget]
  have hBsurj : Surjective B := eP.surjective.comp (hSurj.comp hToSourceSurj)
  let sec := inducedFamilyCompactEquivariantRightInverse p hp S P hS τ hτ σ hσ μ B hB hBsurj
  let L := toSource.comp (sec.val.toLinearMap.comp eP.toLinearMap)
  refine ⟨L, hToSource.comp (sec.val.continuous.comp hToTarget), ?_, ?_⟩
  · intro F
    apply eP.injective
    exact sec.property.1 (eP F)
  · intro k F
    change toSource (sec.val (eP (P.inducedSectionLeftTranslate p σ 0 k.val F))) =
      S.inducedSectionLeftTranslate p τ ν k.val (toSource (sec.val (eP F)))
    rw [hTarget, sec.property.2, hSource]

end Langlands.Archimedean
