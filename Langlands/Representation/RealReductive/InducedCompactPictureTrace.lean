import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Representation.RealReductive.InducedCompactPictureZeroExtension
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-! # The trace of the compact-picture kernel -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A covariant test restricts to a smooth compactly supported test on the zero group. -/
def globalTestFunction_restrictToZeroGroup (hR : R.IsInnerType)
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) :
    GlobalTestFunction (R.zeroReductive hR) :=
  ⟨fun g : R.zeroGroup => f.val g, R.contMDiff_restrict hR f.property.1, f.property.2.1⟩

namespace ParabolicPair

variable (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  [FiniteDimensional ℂ δ.Space]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μ : Measure R.zeroGroup) [IsHaarMeasure μ]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

include μL μN in
/-- For finite-dimensional inducing coefficients, the integrated action of a smooth slice
test is trace class. -/
theorem isTraceClass_compactSupportInductionAction_sliceTest
    (hR : R.IsInnerType) {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) :
    IsTraceClass (P.compactSupportInductionAction δ ν μ
      (globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f))) := by
  exact isTraceClass_of_integrated_hilbertSchmidt (R.zeroReductive hR) _
    (P.isContinuousRepresentation_normalizedInductionRep_zeroGroup δ ν) μ
    (P.isHilbertSchmidt_compactSupportInductionAction δ ν μ μL μN) _

/-- With finite-dimensional unitary inducing coefficients, the trace of the integrated
induced action is the integral of the diagonal kernel trace times the scalar of the
forward Haar formula. -/
theorem exists_pos_map_and_hasTraceOn_inducedCompactPictureKernel (hR : R.IsInnerType)
    (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let w := globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f)
        let B := P.inducedCompactPictureKernel δ ν μL μN w
        Integrable (fun k => operatorTrace (B (k, k))) R.maximalCompactHaar ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ k, operatorTrace (B (k, k)) ∂R.maximalCompactHaar) := by
  obtain ⟨c, hc, hμ, h⟩ :=
    P.exists_pos_map_and_comp_compactSupportInductionAction_orthogonalProjection δ ν μL μN μ hδ
  refine ⟨c, hc, hμ, fun {χ} f => ?_⟩
  let w := globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f)
  let B := P.inducedCompactPictureKernel δ ν μL μN w
  let A := finiteDimensionalKernelOperator R.maximalCompactHaar B
  let T := P.compactSupportInductionAction δ ν μ w
  let S := P.normalizedInductionSpace δ ν
  let d : ℂ := (c : ℝ)
  have hd : d ≠ 0 := by
    change ((c : ℝ) : ℂ) ≠ 0
    exact_mod_cast hc.ne'
  have hT : IsTraceClass T :=
    P.isTraceClass_compactSupportInductionAction_sliceTest δ ν μ μL μN hR f
  have hproj : S.orthogonalProjectionOnto.comp S.subtypeL = ContinuousLinearMap.id ℂ S := by
    ext1 x
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self x
  obtain ⟨hscaled, _, hcyc⟩ :=
    operatorTraceCyclicity S (Lp δ.Space 2 R.maximalCompactHaar) T
      S.subtypeL S.orthogonalProjectionOnto hT
  simp only [ContinuousLinearMap.comp_assoc, hproj, ContinuousLinearMap.comp_id] at hcyc hscaled
  rw [h w] at hcyc hscaled
  have hA : IsTraceClass A := by
    have h' := isTraceClass_smul d⁻¹ (d • A) hscaled
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h'
  let : SecondCountableTopology G := R.secondCountableTopology
  obtain ⟨hi, hdiag⟩ := finiteDimensionalKernelOperator_trace R.maximalCompactHaar B hA
  have heq : integratedOperator (P.normalizedInduction δ ν) μ f = T :=
    ContinuousLinearMap.ext fun _ => rfl
  refine ⟨hi, (hasTraceOn_iff_integratedOperator (P.normalizedInduction δ ν) μ f _).2 ⟨?_, ?_⟩⟩
  · exact heq.symm ▸ hT
  · change operatorTrace (integratedOperator (P.normalizedInduction δ ν) μ f) =
      d * ∫ k, operatorTrace (B (k, k)) ∂R.maximalCompactHaar
    rw [heq, ← hdiag, ← operatorTrace_smul d A hA]
    exact hcyc.symm

/-- With finite-dimensional unitary inducing coefficients, the trace of the integrated
induced action is the integral of the diagonal kernel trace times a positive Haar scalar. -/
theorem exists_pos_hasTraceOn_inducedCompactPictureKernel (hR : R.IsInnerType) (hδ : δ.IsUnitary) :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ),
        let w := globalTestWeight (R.zeroReductive hR) (globalTestFunction_restrictToZeroGroup hR f)
        let B := P.inducedCompactPictureKernel δ ν μL μN w
        Integrable (fun k => operatorTrace (B (k, k))) R.maximalCompactHaar ∧
          HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
            (((c : ℝ) : ℂ) * ∫ k, operatorTrace (B (k, k)) ∂R.maximalCompactHaar) := by
  obtain ⟨c, hc, _, h⟩ :=
    P.exists_pos_map_and_hasTraceOn_inducedCompactPictureKernel δ ν μ μL μN hR hδ
  exact ⟨c, hc, fun f => h f⟩

end ParabolicPair

end Langlands.RealReductive
