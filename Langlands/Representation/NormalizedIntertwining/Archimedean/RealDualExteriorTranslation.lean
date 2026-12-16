import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorFusion
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRaisedSegmentExistence

/-! # A single weight step for centered real discrete segments -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.LocalFactor.Archimedean HighestStep
open private segment from Langlands.Representation.NormalizedIntertwining.Archimedean.RealRaisedSegmentExistence
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem stepParameters (d : ComplexCharacterData) :
    (nextData d).exponent + (nextData d).weight/2 + 1/2 = d.exponent + d.weight/2 + 1 ∧
    (nextData d).exponent - (nextData d).weight/2 + 1/2 = d.exponent - d.weight/2 := by
  constructor <;> simp [nextData] <;> ring

/-- Raising the discrete weight by one and tensoring with the shifted dual
exterior power in degree equal to the length recovers the original centered
quotient on projection to its infinitesimal character. -/
def RealDualExteriorTranslation : Prop :=
  ∀ (d : ComplexCharacterData) (δ δ' : Block ℝ 2),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) → δ'.IsIrreducibleAdmissible →
    IsRealLanglandsParameter δ' [.induced (nextData d)] →
    ∀ {k N : ℕ} (hn : (k+1)*2 = N) (J X : Block ℝ N),
    IsSegmentQuotient J δ k (by decide) hn (-(k : ℝ)/2) →
    IsSegmentQuotient X δ' k (by decide) hn (-(k : ℝ)/2) →
    RealSegmentCentralProjection (dualExteriorCharacter (centeredPairParameter N k d))
      (realBlockPairModule J) (dualExteriorTensor X (k+1) (1/2))

#check RealDualExteriorTranslation

theorem realDualExteriorTranslation : RealDualExteriorTranslation := by
  intro d δ δ' hδ hp hu hδ' hp'
  have hd : 0 < d.weight := hu.2
  have hw : 2 ≤ (nextData d).weight := by change 2 ≤ d.weight+1; omega
  have hds : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t := ⟨_,.induced d,hp,hu,rfl⟩
  have hds' : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ' t :=
    ⟨_,.induced (nextData d),hp',⟨hu.1,by omega⟩,rfl⟩
  have h₀ := isSegmentQuotient_self_zero δ hδ (by decide) rfl
  have h₁ := isSegmentQuotient_self_zero δ' hδ' (by decide) rfl
  obtain ⟨ha,hb⟩ := stepParameters d
  have eδ : ExteriorStepEntry 0 d δ δ' := by
    refine ⟨rfl,hδ,?_,?_⟩
    · have h := realDualExteriorSingleton δ' (nextData d) (1/2) hδ' hds' hp' hw
      rw [ha,hb] at h
      rw [Nat.cast_zero,zero_div,add_zero,add_zero]
      exact h
    · rw [centeredPairParameter_zero]
      exact Singleton.realDualExteriorStep d δ δ δ' δ' hδ hp hu h₀ hδ' hp' h₁
  intro k
  induction k with
  | zero =>
    intro N hn J X hJ hX
    subst N
    change RealSegmentCentralProjection (dualExteriorCharacter (centeredPairParameter 2 0 d)) _ _
    rw [centeredPairParameter_zero]
    exact Singleton.realDualExteriorStep d δ J δ' X hδ hp hu hJ hδ' hp' hX
  | succ k ih =>
    intro N hn J X hJ hX
    by_cases hk : k = 0
    · subst k
      exact realDualExteriorFusion hn d δ δ' δ δ' J X hδ hp hu hδ' hp' h₀ h₁ hJ hX eδ eδ
    obtain ⟨I,hI⟩ := segment δ hδ hds k _ rfl
    obtain ⟨I',hI'⟩ := segment δ' hδ' hds' k _ rfl
    have h := realDualExteriorSegment δ' (nextData d) (1/2) hδ' hds' hp' hw k _ I' rfl
      (Nat.pos_of_ne_zero hk) hI'
    rw [ha,hb] at h
    exact realDualExteriorFusion hn d δ δ' I I' J X hδ hp hu hδ' hp' hI hI' hJ hX eδ
      ⟨rfl,hI.1,h,ih rfl I I' hI hI'⟩

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
