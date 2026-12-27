import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeImages

/-! # Invariance of field volume for compact representatives of a split reflection -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.OppositeImages

open Langlands.GroupScheme.SplitExistence Filter _root_.Topology
open private diag_mul orientation expand from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeImages

variable {F K G : Type*} [RCLike F] [RCLike K] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {C : Subgroup G}

private theorem diag_one : sl2Diag (1 : Fˣ) = 1 := by
  have h := diag_mul (1 : Fˣ) 1
  rw [one_mul] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private theorem upper_zero : sl2Upper (0 : F) = 1 := by
  have h := SL2.sl2Upper_add (0 : F) 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

private theorem noncontracting (hC : IsCompact (C : Set G)) (ψ : SL2.G K →* G)
    (he : Topology.IsEmbedding fun x => ψ (sl2Upper x)) (a : Kˣ) (ha : ψ (sl2Diag a) ∈ C) :
    1 ≤ ‖(a : K)‖ := by
  by_contra! h
  let g := ψ (sl2Diag a)
  let u := ψ (sl2Upper (1 : K))
  have hc : IsClosed ((fun k : G => k * u * k⁻¹) '' (C : Set G)) :=
    (hC.image (by fun_prop)).isClosed
  have ht : Tendsto (fun n : ℕ => ψ (sl2Upper (((a : K) ^ 2) ^ n))) atTop (𝓝 1) := by
    have hpow : ‖(a : K) ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h (by decide)
    have ht := (he.continuous.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpow)
    simpa only [Function.comp_def, upper_zero, map_one] using ht
  have hm : (1 : G) ∈ (fun k : G => k * u * k⁻¹) '' (C : Set G) := by
    apply hc.mem_of_tendsto ht
    filter_upwards with n
    refine ⟨g ^ n, C.pow_mem ha n, ?_⟩
    change g ^ n * u * (g ^ n)⁻¹ = ψ (sl2Upper (((a : K) ^ 2) ^ n))
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have heq (y : K) : g * ψ (sl2Upper y) * g⁻¹ = ψ (sl2Upper ((a : K)^2 * y)) := by
        rw [show g = ψ (sl2Diag a) from rfl, ← map_mul, SL2.root_action, map_mul, mul_inv_cancel_right]
      rw [pow_succ' g, mul_inv_rev, mul_assoc g, ← mul_assoc _ _ g⁻¹,
        mul_assoc g, ih, heq, pow_succ' ((a : K) ^ 2) n]
  obtain ⟨k, _, hk⟩ := hm
  have hu : u = 1 := (MulAut.conj k).injective (hk.trans (map_one _).symm)
  exact one_ne_zero (he.injective (hu.trans (by rw [upper_zero, map_one])))

variable {φ : SL2.G F →* G} {ψ : SL2.G K →* G} (p : OppositeImages φ ψ)

/-- The ratio of the two Weyl representatives is a diagonal element. Its action
and its inverse both belong to a compact group, so the multiplier has norm one. -/
theorem norm_one (hC : IsCompact (C : Set G)) (he : Topology.IsEmbedding fun x => ψ (sl2Upper x))
    (hφ : φ sl2Weyl ∈ C) (hψ : ψ sl2Weyl ∈ C) : ‖p.upper 1‖ = 1 := by
  have hw := p.weyl 1
  rw [diag_one, one_mul, map_mul] at hw
  have ha : ψ (sl2Diag (p.unit 1)) ∈ C := by
    rw [← mul_inv_cancel_right (ψ (sl2Diag (p.unit 1))) (ψ sl2Weyl), ← hw]
    exact C.mul_mem hφ (C.inv_mem hψ)
  have hi : ψ (sl2Diag (p.unit 1)⁻¹) ∈ C := by
    have h : sl2Diag (p.unit 1)⁻¹ = (sl2Diag (p.unit 1))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [diag_mul, mul_inv_cancel, diag_one]
    rw [h, map_inv]
    exact C.inv_mem ha
  have hn := noncontracting hC ψ he _ hi
  rw [Units.val_inv_eq_inv_val, norm_inv, one_le_inv₀ (norm_pos_iff.mpr (p.unit 1).ne_zero)] at hn
  exact le_antisymm hn (noncontracting hC ψ he _ ha)

theorem real_length {φ ψ : SL2.G ℝ →* G} (q : OppositeImages φ ψ)
    (hC : IsCompact (C : Set G)) (he : Topology.IsEmbedding fun x => ψ (sl2Upper x))
    (hφ : φ sl2Weyl ∈ C) (hψ : ψ sl2Weyl ∈ C) (x : ℝ) : |q.upper x| = |x| := by
  have h : q.upper x = x * q.upper 1 := by simpa using q.upper.map_smul x (1 : ℝ)
  rw [h, abs_mul, ← Real.norm_eq_abs (q.upper 1), q.norm_one hC he hφ hψ, mul_one]

open Complex

/-- Real area of the parallelogram spanned by two complex parameters. -/
def unsignedArea (x y : ℂ) : ℝ := |x.re * y.im - y.re * x.im|

theorem complex_area {φ ψ : SL2.G ℂ →* G} (q : OppositeImages φ ψ)
    (hC : IsCompact (C : Set G)) (he : Topology.IsEmbedding fun x => ψ (sl2Upper x))
    (hφ : φ sl2Weyl ∈ C) (hψ : ψ sl2Weyl ∈ C) (x y : ℂ) :
    unsignedArea (q.upper x) (q.upper y) = unsignedArea x y := by
  unfold unsignedArea
  have hn : (q.upper 1).re ^ 2 + (q.upper 1).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, q.norm_one hC he hφ hψ, one_pow]
    ring
  rcases orientation q with hi | hi
  · apply congrArg abs
    rw [expand q x, expand q y, hi]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination (x.re * y.im - y.re * x.im) * hn
  · rw [← abs_neg (x.re * y.im - y.re * x.im)]
    apply congrArg abs
    rw [expand q x, expand q y, hi]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
    linear_combination -(x.re * y.im - y.re * x.im) * hn

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.OppositeImages
