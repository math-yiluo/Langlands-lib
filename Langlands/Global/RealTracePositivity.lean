import Langlands.Global.RealTensorSplitting
import Langlands.Algebra.ProductFieldModuleRank
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Testing total positivity by a rational functional -/

noncomputable section
open NumberField Module

namespace Langlands.Global.TotallyReal

variable {E : Type*} [Field E] [NumberField E] [IsTotallyReal E]

/-- Simultaneous approximation at all real embeddings via the evaluated basis. -/
theorem denseRange_evaluation (E : Type*) [Field E] [NumberField E] [IsTotallyReal E] :
    DenseRange (evaluation E) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 E)
  let f (v : I → ℝ) := ∑ i, v i • evaluationBasis E i
  have hf : Function.Surjective f := fun x => ⟨_, (evaluationBasis E).sum_repr x⟩
  have hc : Continuous f := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  have hd : DenseRange (fun v : I → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  apply (hf.denseRange.comp hd hc).mono
  rintro _ ⟨v, rfl⟩
  refine ⟨∑ i, v i • integralBasis E i, ?_⟩
  simp only [Function.comp_apply, f, map_sum, map_smul, evaluationBasis_apply,
    Rat.cast_smul_eq_qsmul]

theorem trace_real (x : E) :
    (_root_.Algebra.trace ℚ E x : ℝ) = ∑ τ : E →+* ℝ, τ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_sum, ← eq_ratCast (algebraMap ℚ ℂ),
    trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv ((realComplexEmbeddings E).trans
    (RingHom.equivRatAlgHom E ℂ)) _ _ (fun _ => rfl)).symm

/-- Diagonal real form associated to the field trace weighted by `a`. -/
def realTraceQuadratic (a : E) (v : (E →+* ℝ) → ℝ) := ∑ i, i a * v i ^ 2

/-- A nonnegative trace form has nonnegative weights in every real factor. -/
theorem nonneg_of_trace_sq (a : E) (h : ∀ x : E, 0 ≤ _root_.Algebra.trace ℚ E (a * x ^ 2))
    (τ : E →+* ℝ) : 0 ≤ τ a := by
  classical
  let F := realTraceQuadratic a
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2)
  have hn (v) : 0 ≤ F v := by
    apply closure_minimal (s := Set.range (evaluation E)) (t := {v | 0 ≤ F v}) _
      (isClosed_le continuous_const hc) (denseRange_evaluation E v)
    rintro _ ⟨x, rfl⟩
    have hx : 0 ≤ (_root_.Algebra.trace ℚ E (a * x ^ 2) : ℝ) := by exact_mod_cast h x
    rw [trace_real] at hx
    simpa only [Set.mem_ofPred_eq, F, realTraceQuadratic, evaluation_apply, map_mul, map_pow] using hx
  simpa [F, realTraceQuadratic, Finset.sum_ite_eq', mul_ite] using hn (fun i => if i = τ then 1 else 0)

/-- If a rational functional is positive on nonzero squares and nonnegative
on their multiples by a fixed nonzero scalar, the scalar is totally positive. -/
theorem positive_of_sq_test (l : E →ₗ[ℚ] ℚ) (c : E) (hc : c ≠ 0)
    (hl : ∀ x : E, x ≠ 0 → 0 < l (x ^ 2))
    (ht : ∀ x : E, x ≠ 0 → 0 ≤ l (c * x ^ 2)) (τ : E →+* ℝ) : 0 < τ c := by
  let a := Algebra.traceRepresentative l
  have he (x : E) : _root_.Algebra.trace ℚ E (a * x) = l x :=
    Algebra.traceRepresentative_apply l x
  have ha : a ≠ 0 := by
    intro hz
    have hp := hl 1 one_ne_zero
    rw [← he, hz, zero_mul, map_zero] at hp
    exact lt_irrefl _ hp
  have hp : 0 < τ a := by
    refine lt_of_le_of_ne (nonneg_of_trace_sq a ?_ τ) (Ne.symm ((map_ne_zero τ).mpr ha))
    intro x
    rw [he]
    by_cases hx : x = 0
    · simp [hx]
    exact (hl x hx).le
  have hm : 0 ≤ τ (a * c) := by
    apply nonneg_of_trace_sq
    intro x
    rw [mul_assoc, he]
    by_cases hx : x = 0
    · simp [hx]
    exact ht x hx
  rw [map_mul] at hm
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hm hp) (Ne.symm ((map_ne_zero τ).mpr hc))

end Langlands.Global.TotallyReal
