import Langlands.Analysis.BoundaryGramGrowth

/-! # Boundary estimates under a discrepancy of Gram forms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped InnerProductSpace ComplexConjugate Classical
open Module Module.End
namespace Langlands.Analysis

variable {I E B F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

/-- The synthesis norm and the real pairing with the second derivative are
ordered in the same direction for the two families. -/
def GramDomination (w : I → E) (v : I → F) (t : I → ℂ) : Prop :=
  (∀ x, ‖L w x‖ ≤ ‖L v x‖) ∧ ∀ x, (⟪L w x, L w (t * (t * x))⟫_ℂ).re ≤
    (⟪L v x, L v (t * (t * x))⟫_ℂ).re

private theorem weighted_gram_le {w : I → E} {v : I → F}
    (he : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ)
    (hd : ∀ i, ‖w i‖ ≤ ‖v i‖) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (x : I → ℂ) :
    (⟪L w x, L w (fun i => (a i : ℂ) * x i)⟫_ℂ).re ≤
      (⟪L v x, L v (fun i => (a i : ℂ) * x i)⟫_ℂ).re := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  by_cases hij : i = j
  · subst j
    have ea : (a i : ℂ) * x i * conj (x i) = ((‖x i‖ ^ 2 : ℝ) : ℂ) * a i := by
      rw [mul_assoc, Complex.mul_conj', mul_comm, Complex.ofReal_pow]
    simp only [← mul_assoc ((a i : ℂ) * x i), ea]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2)
      (mul_nonneg (sq_nonneg _) (ha i))
  · rw [he i j hij]

/-- Agreement of the off-diagonal entries and ordering of the diagonal suffice
for real rates. -/
theorem GramDomination.of_real {w : I → E} {v : I → F} (d : I → ℝ)
    (he : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ)
    (hd : ∀ i, ‖w i‖ ≤ ‖v i‖) : GramDomination w v (fun i => d i) := by
  constructor
  · intro x
    have hh := weighted_gram_le he hd (fun _ => 1) (fun _ => zero_le_one) x
    simp only [Complex.ofReal_one, one_mul, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  · intro x
    have hf : (fun i => (d i : ℂ)) * ((fun i => (d i : ℂ)) * x) =
        fun i => ((d i ^ 2 : ℝ) : ℂ) * x i := by
      funext i
      rw [Pi.mul_apply, Pi.mul_apply, Complex.ofReal_pow, sq, mul_assoc]
    rw [hf]
    exact weighted_gram_le he hd _ (fun i => sq_nonneg (d i)) x

private theorem shifted (v : I → F) (t : I → ℂ) (μ : ℝ) (x : I → ℂ) :
    (⟪L v x, L v (fun i => (μ - t i ^ 2) * x i)⟫_ℂ).re =
      μ * ‖L v x‖ ^ 2 - (⟪L v x, L v (t * (t * x))⟫_ℂ).re := by
  have hf : (fun i => ((μ : ℂ) - t i ^ 2) * x i) = (μ : ℂ) • x - t * (t * x) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hf, map_sub, map_smul, inner_sub_right, inner_smul_right, Complex.sub_re]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

namespace HasBoundaryGram
variable {w : I → E} {b : I → B} {t : I → ℂ} {v : I → F} {R : ℝ}
  (h : HasBoundaryGram w b t) (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0)
  (hR : 0 < R) (ht : ∀ i, ‖t i‖ ≤ R)
local notation "W" => LinearMap.range (L w)
local notation "J" => LinearMap.rangeRestrict (L w)
include h

private theorem derivative_pairing (x : I → ℂ) (hx : L b x = 0) :
    -(⟪L w x, L w (t * (t * x))⟫_ℂ).re = ‖L w (t * x)‖ ^ 2 := by
  have he := h.energy 0 x hx
  rw [shifted, zero_mul, zero_sub, zero_add] at he
  exact he

include hi hb

theorem synthesis_injective : Function.Injective (L w) := by
  have he : finrank ℂ (I → ℂ) = finrank ℂ W := le_antisymm
    (by rw [Module.finrank_pi]; exact h.card_le hi hb) (L w).finrank_range_le
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr
    (L w).surjective_rangeRestrict
  exact fun _ _ hxy => hinj (Subtype.ext hxy)

private theorem derivative_injective (x : I → ℂ) (hx : L w (t * x) = 0) : x = 0 := by
  have ht0 : t * x = 0 := h.synthesis_injective hi hb (hx.trans (map_zero (L w)).symm)
  funext i
  have hn : t i ≠ 0 := by
    intro he
    apply hb i
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [h i i, he, map_zero, add_zero, zero_mul]
  exact (mul_eq_zero.mp (show t i * x i = 0 from congrFun ht0 i)).resolve_left hn

include hR ht

omit hi hb in
private theorem pullback (M : Module.End ℂ (I → ℂ)) :
    ∃ A : Submodule ℂ (I → ℂ), Fintype.card I ≤ 2 * finrank ℂ A ∧
      ∀ x ∈ A, ‖L w (t * M x)‖ ≤ (1 + R) ^ 2 * ‖L w (M x)‖ := by
  obtain ⟨D, _, hD, _⟩ := h.maps
  obtain ⟨V, hdim, hV⟩ := (h.spectrumBound hD ht).exists_subspace hR
  let f := V.mkQ.comp ((J).comp M)
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have hr := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    have hv := V.finrank_quotient_add_finrank
    have hw := (L w).finrank_range_le
    rw [Module.finrank_pi] at hr hw
    omega
  · intro x hx
    have he : J (M x) ∈ V := (Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hx)
    have hv := hV _ he
    rw [hD] at hv
    exact hv

private theorem coefficients (hc : GramDomination w v t ∨ GramDomination v w t) :
    ∃ A : Submodule ℂ (I → ℂ), Fintype.card I ≤ 2 * finrank ℂ A ∧
      ∀ x ∈ A, L b x = 0 → (L v x = 0 → x = 0) ∧
        -(⟪L v x, L v (t * (t * x))⟫_ℂ).re ≤ (1 + R) ^ 4 * ‖L v x‖ ^ 2 := by
  rcases hc with hc | hc
  · obtain ⟨A, hA, ha⟩ := h.pullback hR ht LinearMap.id
    refine ⟨A, hA, fun x hx hx0 => ⟨fun hv => ?_, ?_⟩⟩
    · apply h.synthesis_injective hi hb
      rw [map_zero, ← norm_le_zero_iff]
      exact (hc.1 x).trans_eq (by rw [hv, norm_zero])
    · have hd : ‖L w (t * x)‖ ≤ (1 + R) ^ 2 * ‖L v x‖ :=
        (ha x hx).trans (mul_le_mul_of_nonneg_left (hc.1 x) (sq_nonneg _))
      have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
      rw [mul_pow, ← pow_mul] at hh
      exact (neg_le_neg (hc.2 x)).trans ((h.derivative_pairing x hx0).trans_le hh)
  · obtain ⟨A, hA, ha⟩ := h.pullback hR ht (LinearMap.mul ℂ _ t)
    refine ⟨A, hA, fun x hx hx0 => ?_⟩
    have hlow : ‖L w (t * x)‖ ^ 2 ≤ -(⟪L v x, L v (t * (t * x))⟫_ℂ).re :=
      (h.derivative_pairing x hx0).symm.trans_le (neg_le_neg (hc.2 x))
    have hup : -(⟪L v x, L v (t * (t * x))⟫_ℂ).re ≤
        ((1 + R) ^ 2 * ‖L v x‖) * ‖L w (t * x)‖ := calc
      _ ≤ ‖⟪L v x, L v (t * (t * x))⟫_ℂ‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖L v x‖ * ‖L v (t * (t * x))‖ := norm_inner_le_norm _ _
      _ ≤ ‖L v x‖ * ((1 + R) ^ 2 * ‖L w (t * x)‖) :=
        mul_le_mul_of_nonneg_left ((hc.1 _).trans (ha x hx)) (norm_nonneg _)
      _ = _ := by ring
    have hd : ‖L w (t * x)‖ ≤ (1 + R) ^ 2 * ‖L v x‖ := by
      by_cases hz : L w (t * x) = 0
      · rw [hz, norm_zero]; positivity
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
      rw [← sq]
      exact hlow.trans hup
    constructor
    · intro hv
      rw [hv, norm_zero, mul_zero, norm_le_zero_iff] at hd
      exact h.derivative_injective hi hb x hd
    · refine hup.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
      ring

/-- The large subspace bound survives a discrepancy in the Gram forms of
either sign, when the second derivative comparison has the same sign. -/
theorem exists_subspace_of_comparison (hc : GramDomination w v t ∨ GramDomination v w t) (μ : ℝ) :
    ∃ V : Submodule ℂ F, FiniteDimensional ℂ V ∧
      Fintype.card I ≤ 2 * (finrank ℂ (LinearMap.range (L b)) + finrank ℂ V) ∧
      ∀ y ∈ V, ∃ x : I → ℂ, L b x = 0 ∧ L v x = y ∧
        (⟪y, L v (fun i => (μ - t i ^ 2) * x i)⟫_ℂ).re ≤
          (μ + (1 + R) ^ 4) * ‖y‖ ^ 2 := by
  obtain ⟨A, ha, hA⟩ := h.coefficients hi hb hR ht hc
  let f := (L b).rangeRestrict.domRestrict A
  let j := ((L v).domRestrict A).domRestrict (LinearMap.ker f)
  have hz (x : LinearMap.ker f) : L b x.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  refine ⟨LinearMap.range j, inferInstance, ?_, ?_⟩
  · have hinj : Function.Injective j := by
      intro x y he
      have hd : L v (x - y).val.val = 0 := by
        exact (map_sub (L v) x.val.val y.val.val).trans (sub_eq_zero.mpr he)
      have hxy := (hA _ (x - y).val.property (hz _)).1 hd
      exact sub_eq_zero.mp (Subtype.ext (Subtype.ext hxy))
    rw [LinearMap.finrank_range_of_inj hinj]
    have he := f.finrank_range_add_finrank_ker
    have hl := Submodule.finrank_le (LinearMap.range f)
    omega
  · rintro _ ⟨y, rfl⟩
    refine ⟨y.val.val, hz y, rfl, ?_⟩
    change (⟪L v y.val.val, L v _⟫_ℂ).re ≤ _ * ‖L v y.val.val‖ ^ 2
    rw [shifted, add_mul, sub_eq_add_neg]
    exact add_le_add_right (hA _ y.val.property (hz y)).2 _

end HasBoundaryGram
end Langlands.Analysis
