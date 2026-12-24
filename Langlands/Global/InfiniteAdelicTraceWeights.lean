import Langlands.Global.InfiniteAdelicComplexCoefficients

/-! # Complexified place weights for the sum of real parts -/

noncomputable section

open NumberField
open scoped TensorProduct Classical ComplexOrder

set_option autoImplicit false

namespace Langlands.Global.InfiniteAdelicGroupPoints

variable (F : Type*) [Field F] [NumberField F]

local notation "Place" => ArchimedeanGL.ComplexifiedPlace F

/-- Each infinite place has total weight one, shared equally by its complex factors. -/
def traceWeight : Place → ℂ
  | .inl _ => 1
  | .inr _ => 1 / 2

omit [NumberField F] in
theorem traceWeight_nonneg (v : Place) : 0 ≤ traceWeight F v := by
  cases v with
  | inl v => exact zero_le_one
  | inr v =>
    have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simpa only [traceWeight, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      Complex.zero_le_real.mpr h

omit [NumberField F] in
/-- Real parts agree for the completion atlas and the canonical complex embedding. -/
theorem re_extensionEmbedding (v : InfinitePlace F) (z : v.Completion) :
    letI := InfinitePlaceGroupPoints.completionRCLike F v
    (InfinitePlace.Completion.extensionEmbedding v z).re = RCLike.re z := by
  let := InfinitePlaceGroupPoints.completionRCLike F v
  let e := InfinitePlace.Completion.extensionEmbedding v
  have hn (x : v.Completion) : RCLike.normSq (e x) = RCLike.normSq x := by
    rw [RCLike.normSq_eq_def', RCLike.normSq_eq_def',
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero e)]
  have h := hn (z + 1)
  rw [map_add, map_one, RCLike.normSq_add, RCLike.normSq_add, hn] at h
  simp only [map_one, mul_one] at h
  change RCLike.re (e z) = RCLike.re z
  linarith

theorem complexifiedAdeleEvaluation_mixed (x : InfiniteAdeleRing F) (v : Place) :
    letI := realAlgebra F
    complexifiedAdeleEvaluation F v x = ArchimedeanGL.complexifiedPlaceValue F
      (InfiniteAdeleRing.ringEquiv_mixedSpace F x) v := by
  let := realAlgebra F
  change ArchimedeanGL.complexifiedScalarCoordinates F
    ((1 : ℂ) ⊗ₜ[ℝ] (mixedSpaceRealAlgEquiv F x)) v = _
  rw [ArchimedeanGL.complexifiedScalarCoordinates_tmul, one_mul]
  rfl

/-- Unweighted real parts on the completions are a weighted sum of complex evaluations. -/
theorem sum_re_eq_sum_traceWeight (x : InfiniteAdeleRing F) :
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := realAlgebra F
    ((∑ v : InfinitePlace F, RCLike.re (x v) : ℝ) : ℂ) =
      ∑ v : Place, traceWeight F v * complexifiedAdeleEvaluation F v x := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := realAlgebra F
  rw [Complex.ofReal_sum, InfinitePlace.sum_eq_sum_add_sum, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    rw [complexifiedAdeleEvaluation_mixed, traceWeight, one_mul,
      ArchimedeanGL.complexifiedPlaceValue, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply congrArg Complex.ofReal
    rw [← re_extensionEmbedding F]
    exact congrArg Complex.re
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply v.2 (x v.1)).symm
  · apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.sum_bool, ← re_extensionEmbedding F]
    simp only [complexifiedAdeleEvaluation_mixed, traceWeight,
      ArchimedeanGL.complexifiedPlaceValue, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    generalize InfinitePlace.Completion.extensionEmbedding v.1 (x v.1) = z
    apply Complex.ext <;> simp
    ring

end Langlands.Global.InfiniteAdelicGroupPoints
