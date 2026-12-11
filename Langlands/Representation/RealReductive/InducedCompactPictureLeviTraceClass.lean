import Langlands.Representation.RealReductive.InducedCompactPictureLeviHilbertSchmidt
import Langlands.Representation.RealReductive.InducedCompactPictureLeviZeroExtension
import Langlands.Representation.RealReductive.InducedCompactPictureTrace
import Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter

/-! # Trace class for induced actions of smooth slice tests -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Extend a smooth compactly supported test on the zero group constantly
along the central split component of the ambient group. -/
def globalTestFunction_extendToGroup (hI : R.IsInnerType)
    (f : GlobalTestFunction (R.zeroReductive hI)) : TestFunction R 1 :=
  ⟨R.extendTestFunction hI 1 f.val,
    R.extendTestFunction_mem_testFunction hI 1
      (show Continuous (fun _ : R.splitComponent => (1 : ℂ)) from continuous_const)
      (((R.zeroReductive hI).mem_testFunction_of_fullSlice
        (R.zeroGroup_zeroReductive hI) (R.zeroReductive_lieSplitComponent hI)).mpr f.property)⟩

@[simp]
theorem globalTestFunction_extendToGroup_apply_zeroGroup (hI : R.IsInnerType)
    (f : GlobalTestFunction (R.zeroReductive hI)) (g : R.zeroGroup) :
    (globalTestFunction_extendToGroup hI f).val (g : G) = f.val g :=
  congrFun (R.extendTestFunction_restrict hI 1 f.val) g

namespace ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μM : Measure P.zeroLevi.zeroGroup) [IsHaarMeasure μM] [IsInvInvariant μM]
  (μA : Measure P.splitPartSlice) [IsHaarMeasure μA]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]
  (μ : Measure R.zeroGroup) [IsHaarMeasure μ]

local notation "S" => P.normalizedInductionSpace δ ν
local notation "dk" => R.maximalCompactHaar

include μA μN in
/-- An inducing regular character suffices for trace class of the integrated
induced action of every smooth compactly supported test on the zero group. -/
theorem isTraceClass_compactSupportInductionAction_of_regularCharacter
    (hI : R.IsInnerType) (hδ : δ.IsUnitary) {χM : P.zeroLevi.splitComponent →* ℂˣ}
    {Θδ : P.zeroLevi.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (f : GlobalTestFunction (R.zeroReductive hI)) :
    IsTraceClass (P.compactSupportInductionAction δ ν μ (globalTestWeight _ f)) := by
  apply isTraceClass_of_integrated_smooth_hilbertSchmidt (R.zeroReductive hI) _
    (P.isContinuousRepresentation_normalizedInductionRep_zeroGroup δ ν) μ _ f
  intro a
  let F := globalTestWeight (R.zeroReductive hI) a
  let B := P.inducedLeviKernelOperator δ ν μM μA μN F
  have hB : IsHilbertSchmidt B :=
    P.isHilbertSchmidt_inducedLeviKernelOperator μA μN ν μM δ hδ hΘ
      (globalTestFunction_extendToGroup hI a) F
      (fun g => (globalTestFunction_extendToGroup_apply_zeroGroup hI a g).symm)
  obtain ⟨c, _, _, h⟩ :=
    P.exists_pos_map_and_inducedLeviKernelOperator_eq_extension δ ν μM μA μN μ hδ
  change IsHilbertSchmidt (P.compactSupportInductionAction δ ν μ F)
  have hop : P.compactSupportInductionAction δ ν μ F =
      ((c : ℝ) : ℂ) • (S).orthogonalProjectionOnto.comp (B.comp (S).subtypeL) := by
    ext1 x
    have hx := DFunLike.congr_fun (h F) ((S).subtypeL x)
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hx
    simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul,
      Submodule.subtypeL_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using
      congrArg (S).orthogonalProjectionOnto hx
  rw [hop]
  exact isHilbertSchmidt_smul _ _ (isHilbertSchmidt_postcomp _ _
    (isHilbertSchmidt_precomp _ _ hB))

/-- The full compact-picture Levi kernel is trace class for smooth tests. The
trace of the integrated action equals its trace times the forward Haar scalar. -/
theorem exists_pos_map_and_trace_inducedLeviKernelOperator
    (hI : R.IsInnerType) (hδ : δ.IsUnitary) {χM : P.zeroLevi.splitComponent →* ℂˣ}
    {Θδ : P.zeroLevi.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction δ χM μM Θδ) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • (((P.leviSliceProductMeasure μM μA).prod μN).prod dk).map
        P.inducingSliceCompactMul ∧
      ∀ f : GlobalTestFunction (R.zeroReductive hI),
        let w := globalTestWeight (R.zeroReductive hI) f
        let T := P.compactSupportInductionAction δ ν μ w
        let B := P.inducedLeviKernelOperator δ ν μM μA μN w
        IsTraceClass T ∧ IsTraceClass B ∧ operatorTrace T = ((c : ℝ) : ℂ) * operatorTrace B := by
  obtain ⟨c, hc, hμ, hExt⟩ :=
    P.exists_pos_map_and_inducedLeviKernelOperator_eq_extension δ ν μM μA μN μ hδ
  refine ⟨c, hc, hμ, fun f => ?_⟩
  let w := globalTestWeight (R.zeroReductive hI) f
  let T := P.compactSupportInductionAction δ ν μ w
  let B := P.inducedLeviKernelOperator δ ν μM μA μN w
  let d : ℂ := (c : ℝ)
  have hd : d ≠ 0 := by
    change ((c : ℝ) : ℂ) ≠ 0
    exact_mod_cast hc.ne'
  have hT : IsTraceClass T :=
    P.isTraceClass_compactSupportInductionAction_of_regularCharacter δ ν μM μA μN μ hI hδ hΘ f
  have hproj : (S).orthogonalProjectionOnto.comp (S).subtypeL = ContinuousLinearMap.id ℂ S := by
    ext1 x
    exact (S).orthogonalProjectionOnto_mem_subspace_eq_self x
  obtain ⟨hscaled, _, hcyc⟩ :=
    operatorTraceCyclicity S (Lp δ.Space 2 dk) T (S).subtypeL (S).orthogonalProjectionOnto hT
  simp only [ContinuousLinearMap.comp_assoc, hproj, ContinuousLinearMap.comp_id] at hscaled hcyc
  rw [hExt w] at hscaled hcyc
  have hB : IsTraceClass B := by
    have h' := isTraceClass_smul d⁻¹ (d • B) hscaled
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h'
  exact ⟨hT, hB, hcyc.symm.trans (operatorTrace_smul d B hB)⟩

end ParabolicPair
end Langlands.RealReductive
