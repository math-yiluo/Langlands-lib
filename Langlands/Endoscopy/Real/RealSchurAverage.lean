import Langlands.Endoscopy.Real.RealHilbertSchur
import Langlands.Endoscopy.Real.RealTraceExpansion
import Langlands.Analysis.TraceClassKernelDiagonalCore

/-! # Integrating trace products under conjugation -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Langlands.Endoscopy.Real.HilbertSchur

variable {G E : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (μ : Measure G)

/-- Pair the translate of `A` by conjugation with `B`, written in cyclic order. -/
def conjugateTrace (π : G →* (E →L[ℂ] E)) (A B : E →L[ℂ] E) (g : G) : ℂ :=
  operatorTrace (((π g⁻¹).comp (B.comp (π g))).comp A)

variable (h : ∀ x y, MemLp (fun g => ⟪x,π g y⟫_ℂ) 2 μ)
  (hu : ∀ g x y, ⟪π g x,π g y⟫_ℂ = ⟪x,y⟫_ℂ) (hi : IsTopologicallyIrreducible π)
  {A B : E →L[ℂ] E}

private def entry (D : TraceExpansion A) (F : TraceExpansion B) (p : D.I × F.I) (g : G) : ℂ :=
  conj ⟪F.x p.2,π g (D.z p.1)⟫_ℂ * ⟪F.z p.2,π g (D.x p.1)⟫_ℂ

private theorem sum_bound (D : TraceExpansion A) (F : TraceExpansion B) :
    Summable (fun p : D.I × F.I => (‖D.z p.1‖ * ‖D.x p.1‖) * (‖F.z p.2‖ * ‖F.x p.2‖)) :=
  D.summable.mul_of_nonneg F.summable (fun _ => by positivity) (fun _ => by positivity)

omit [MeasurableSpace G] in
include hu in
private theorem conjugateTrace_eq (D : TraceExpansion A) (F : TraceExpansion B) (g : G) :
    conjugateTrace π A B g = ∑' p, entry π D F p g := by
  have hn (x : E) : ‖π g x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π g x),hu,← norm_eq_sqrt_re_inner]
  have hs : Summable (fun p => entry π D F p g) := by
    apply (sum_bound D F).of_norm_bounded
    intro p
    rw [entry,norm_mul,RCLike.norm_conj]
    apply (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _)
      (by positivity)).trans
    rw [hn,hn]
    exact le_of_eq (by ring)
  rw [conjugateTrace,D.trace,hs.tsum_prod]
  apply tsum_congr
  intro i
  simp only [ContinuousLinearMap.comp_apply,FormalAdjointCommutant.inner_map_right π hu g⁻¹,inv_inv]
  rw [F.pairing]
  apply tsum_congr
  intro j
  simp only [entry,inner_conj_symm]

variable [MeasurableMul G] [μ.IsMulRightInvariant] [MeasurableInv G] [μ.IsInvInvariant]

include hu hi in
/-- Schur averaging for two trace-class operators, with absolute convergence. -/
theorem conjugateTrace_integral {v : E} (hv : v ≠ 0) (hA : IsTraceClass A) (hB : IsTraceClass B) :
    Integrable (conjugateTrace π A B) μ ∧
    (∫ g, conjugateTrace π A B g ∂μ) = schurFactor π μ h v * operatorTrace A * operatorTrace B := by
  obtain ⟨D⟩ := TraceExpansion.nonempty hA
  obtain ⟨F⟩ := TraceExpansion.nonempty hB
  let : Countable D.I := D.countable
  let : Countable F.I := F.countable
  have hint (p : D.I × F.I) : Integrable (entry π D F p) μ :=
    integrable_product π μ h (F.x p.2) (D.z p.1) (F.z p.2) (D.x p.1)
  have hsum : Summable (fun p => ∫ g, ‖entry π D F p g‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ ((sum_bound D F).mul_left ‖schurFactor π μ h v‖)
    intro p
    apply (integral_norm_product_le π μ h hu hi hv (F.x p.2) (D.z p.1) (F.z p.2) (D.x p.1)).trans
    exact le_of_eq (by ac_rfl)
  rw [funext (conjugateTrace_eq π hu D F)]
  refine ⟨KernelDiagonal.integrable_tsum_of_summable_integral_norm hint hsum,?_⟩
  rw [← integral_tsum_of_summable_integral_norm hint hsum,D.trace_eq,F.trace_eq,mul_assoc,
    tsum_mul_tsum_of_summable_norm D.summable_diagonal.norm F.summable_diagonal.norm,← tsum_mul_left]
  apply tsum_congr
  intro p
  unfold entry
  rw [integral_product π μ h hu hi hv]
  ac_rfl

end Langlands.Endoscopy.Real.HilbertSchur
