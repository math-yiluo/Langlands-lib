import Langlands.Covering.KazhdanPatterson.KPDiscreteLabelSpace
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Positive diagonal traces of squares extended by zero -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : Set (Submodule ℂ H)) (M : Submodule ℂ H) [CompleteSpace M] (T : M →L[ℂ] M)

local notation "W" => (M.subtypeL ∘L (star T * T)) ∘L M.orthogonalProjectionOnto

/-- The trace weight of the extension of a positive square from a closed subspace. -/
def kpDiscreteSquareWeight (X : Submodule ℂ H) : ℂ := kpDiscreteTraceWeight B W X

variable (X : Submodule ℂ H) [CompleteSpace X]
local notation "S" => X.orthogonalProjectionOnto ∘L W ∘L X.subtypeL
local notation "Y" => T ∘L M.orthogonalProjectionOnto ∘L X.subtypeL

omit [CompleteSpace H] in
private theorem square_diagonal (x : X) :
    ⟪x, S x⟫_ℂ = ((‖Y x‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪x, X.orthogonalProjectionOnto (W x)⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  let z := M.orthogonalProjectionOnto x
  change ⟪(x : H), ((star T * T) z : M).val⟫_ℂ = _
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact Langlands.TraceFormula.inner_star_mul_self_apply T z

private theorem square_diagonal_sum (h : X ∈ B ∧ IsClosed (X : Set H)) :
    let b := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ X))
    kpDiscreteSquareWeight B M T X = ((∑' i, ‖Y (b i)‖ ^ 2 : ℝ) : ℂ) := by
  intro b
  have he : kpDiscreteSquareWeight B M T X = operatorTrace (S) := dite_eq_left h
  rw [he, operatorTrace, traceIn, Complex.ofReal_tsum]
  exact tsum_congr fun i => square_diagonal M T X (b i)

omit [CompleteSpace X] in
theorem kpDiscreteSquareWeight_nonneg : 0 ≤ (kpDiscreteSquareWeight B M T X).re := by
  by_cases h : X ∈ B ∧ IsClosed (X : Set H)
  · have : CompleteSpace X := h.2.completeSpace_coe
    rw [square_diagonal_sum B M T X h, Complex.ofReal_re]
    exact tsum_nonneg fun i => sq_nonneg _
  · have he : kpDiscreteSquareWeight B M T X = 0 := dite_eq_right h
    simp [he]

omit [CompleteSpace X] in
theorem kpDiscreteSquareWeight_pos (h : X ∈ B) (hcl : IsClosed (X : Set H))
    (ht : IsTraceClass W) (x : M) (hx : x.val ∈ X) (hn : T x ≠ 0) :
    0 < (kpDiscreteSquareWeight B M T X).re := by
  have : CompleteSpace X := hcl.completeSpace_coe
  let b := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ X))
  have hs : IsTraceClass (S) := isTraceClass_sandwich (W) X.orthogonalProjectionOnto X.subtypeL ht
  have hsum : Summable fun i => ‖Y (b i)‖ ^ 2 := by
    refine (operatorTraceBasis X (S) _ b hs).1.congr fun i => ?_
    rw [square_diagonal, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [square_diagonal_sum B M T X ⟨h,hcl⟩, Complex.ofReal_re]
  by_contra! hh
  have hz : ∑' i, ‖Y (b i)‖ ^ 2 = 0 := le_antisymm hh (tsum_nonneg fun i => sq_nonneg _)
  have hz' := hsum.hasSum
  rw [hz] at hz'
  have hzero : (Y) = 0 := by
    have hdense : Dense (Submodule.span ℂ (Set.range b) : Set X) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨i,rfl⟩
    have hi := congrFun ((hasSum_zero_iff_of_nonneg fun i => sq_nonneg _).mp hz') i
    simpa using hi
  have hx' := DFunLike.congr_fun hzero (⟨x.val,hx⟩ : X)
  change T (M.orthogonalProjectionOnto x.val) = 0 at hx'
  exact hn (by simpa using hx')

end Langlands.KazhdanPatterson
