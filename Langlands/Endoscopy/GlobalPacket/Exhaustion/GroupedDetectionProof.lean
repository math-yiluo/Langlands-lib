import Langlands.Endoscopy.GlobalPacket.Exhaustion.GroupedDetection

/-! # Positivity and approximation for grouped detection -/

open scoped InnerProductSpace
open Langlands.Analysis.OperatorIdeals

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe u v w

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Only the operator with the given diagonal needs to be trace class. -/
private theorem trace_diagonal (A : K →L[ℂ] K) (B : K →L[ℂ] H) (hA : IsTraceClass A)
    (h : ∀ x, ⟪x, A x⟫_ℂ = ((‖B x‖ ^ 2 : ℝ) : ℂ)) :
    0 ≤ (operatorTrace A).re ∧ ((operatorTrace A).re = 0 → B = 0) := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis ℂ K
  have hb := operatorTraceBasis K A ι b hA
  have hs : Summable fun i => ‖B (b i)‖ ^ 2 := by
    refine hb.1.congr fun i => ?_
    rw [h, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have ht : operatorTrace A = ((∑' i, ‖B (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hb.2, traceIn, Complex.ofReal_tsum]
    exact tsum_congr fun i => h (b i)
  rw [ht, Complex.ofReal_re]
  refine ⟨tsum_nonneg fun i => sq_nonneg _, fun hzero => ?_⟩
  have hz := hs.hasSum
  rw [hzero] at hz
  have hdense : Dense (Submodule.span ℂ (Set.range b) : Set K) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨i, rfl⟩
  have hi := congrFun ((hasSum_zero_iff_of_nonneg fun i => sq_nonneg _).mp hz) i
  simpa using hi

private theorem inner_compressed_square (E : Submodule ℂ H) [CompleteSpace E]
    (T : H →L[ℂ] H) (x y : E) :
    ⟪x, orthogonalCompression E (star T * T) y⟫_ℂ = ⟪T x.val, T y.val⟫_ℂ := by
  change ⟪x, E.orthogonalProjectionOnto ((star T) (T y.val))⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem trace_difference (E : Submodule ℂ H) [CompleteSpace E]
    (W : Submodule ℂ E) [CompleteSpace W] (T : H →L[ℂ] H)
    (ht : IsTraceClass (orthogonalCompression E (star T * T))) :
    let A := orthogonalCompression E (star T * T)
    let d := (operatorTrace A - operatorTrace (E := W) (orthogonalCompression W A)).re
    0 ≤ d ∧ (d = 0 → ∀ x : E, x ∈ Wᗮ → T x.val = 0) := by
  intro A d
  let B := (T.comp E.subtypeL).comp Wᗮ.subtypeL
  obtain ⟨-, htc, he⟩ := operatorTrace_orthogonalCompression_add W A ht
  have hd : d = (operatorTrace (E := Wᗮ) (orthogonalCompression Wᗮ A)).re := by
    unfold d
    rw [he, add_sub_cancel_left]
  have hdiag (x : Wᗮ) :
      ⟪x, orthogonalCompression Wᗮ A x⟫_ℂ = ((‖B x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x, Wᗮ.orthogonalProjectionOnto (A x.val)⟫_ℂ =
      ((‖T x.val.val‖ ^ 2 : ℝ) : ℂ)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      inner_compressed_square E T, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have htr := trace_diagonal (K := Wᗮ) _ B htc hdiag
  rw [hd]
  refine ⟨htr.1, ?_⟩
  intro hz x hx
  change B ⟨x, hx⟩ = 0
  rw [htr.2 hz]
  rfl

theorem groupedDetection : GroupedDetectionStatement.{u,v,w} := by
  intro H _ _ _ J I E _ W _ T z ht hs hw
  have hvanish (j : J) (i : I j) (x : E j i) (hx : x ∈ (W j i)ᗮ) : T j x.val = 0 := by
    have hdiff (k : I j) := trace_difference (E j k) (W j k) (T j) (ht j k)
    have hsum := Complex.reCLM.hasSum ((hs j).sub (hw j))
    rw [sub_self, map_zero] at hsum
    exact (hdiff i).2 (congrFun ((hasSum_zero_iff_of_nonneg
      fun k => (hdiff k).1).mp hsum) i) x hx
  refine ⟨hvanish, ?_⟩
  intro C hC hW x hx
  apply hC.closure_subset
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨j, i, hxi, he⟩ := hx ε hε
  let y : E j i := orthogonalCompression (E j i) (star (T j) * T j) ⟨x, hxi⟩
  have hy : y ∈ W j i := by
    rw [← (W j i).orthogonal_orthogonal]
    apply (W j i)ᗮ.mem_orthogonal y |>.mpr
    intro v hv
    unfold y
    rw [inner_compressed_square, hvanish j i v hv, inner_zero_left]
  refine ⟨y.val, hW j i y hy, ?_⟩
  rw [dist_eq_norm]
  have hle := (E j i).norm_starProjection_apply_le (x - (star (T j) * T j) x)
  rw [map_sub, (E j i).starProjection_eq_self_iff.mpr hxi] at hle
  exact lt_of_le_of_lt hle he

end Langlands.Endoscopy.GlobalPacket.Exhaustion
