import Langlands.Representation.RealReductive.InvolutionInvariantCasimirFormStatement
import Langlands.Representation.RealReductive.TraceCasimirFormProof

/-! # Proof of invariance of the trace Casimir form -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

private theorem regularTrace_antiInvolution (s : AlgebraInvolution ℝ 𝔸) (z : 𝔸) :
    regularTrace 𝔸 (s z) = LinearMap.trace ℝ 𝔸 (LinearMap.mulRight ℝ z) := by
  let e := LinearEquiv.ofInvolutive s.linear s.involutive
  have he : e.conj (LinearMap.mulRight ℝ z) = LinearMap.mulLeft ℝ (s z) := by
    ext x
    change s (s x * z) = s z * x
    rw [s.apply_mul, s.apply_apply]
  rw [regularTrace_apply, ← he, LinearMap.trace_conj']

private theorem involutionInvariantForm_eq_traces (t : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) :
    involutionInvariantForm t x y =
      regularTrace 𝔸 (x * y) + LinearMap.trace ℝ 𝔸 (LinearMap.mulRight ℝ (x * y)) := by
  rw [involutionInvariantForm, ← t.apply_mul, regularTrace_antiInvolution]

private theorem involutionInvariantForm_neg_antiInvolution
    (t s : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) :
    involutionInvariantForm t (-s x) (-s y) = involutionInvariantForm t x y := by
  rw [involutionInvariantForm_comm t x y, involutionInvariantForm_eq_traces,
    involutionInvariantForm_eq_traces, neg_mul_neg, ← s.apply_mul,
    regularTrace_antiInvolution s]
  have h : LinearMap.trace ℝ 𝔸 (LinearMap.mulRight ℝ (s (y * x))) =
      regularTrace 𝔸 (y * x) := by
    rw [← regularTrace_antiInvolution s, s.apply_apply]
  rw [h, add_comm]

variable [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem involutionInvariantCasimirForm_of_traceForm (R : RealReductiveGroup 𝔸 G)
    (hTrace : ∃ B : R.CasimirForm,
      ∀ X Y, B.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸)) :
    InvolutionInvariantCasimirFormStatement R := by
  intro s D hD
  obtain ⟨B, hB⟩ := hTrace
  refine ⟨B, hB, fun X Y => ?_⟩
  rw [hB, hB, hD, hD, involutionInvariantForm_neg_antiInvolution]

/-- The trace Casimir form is invariant under the differential of an inverse involution. -/
theorem involutionInvariantCasimirForm (R : RealReductiveGroup 𝔸 G) :
    InvolutionInvariantCasimirFormStatement R :=
  involutionInvariantCasimirForm_of_traceForm R (traceCasimirForm_spec R)

end Langlands.RealReductive
