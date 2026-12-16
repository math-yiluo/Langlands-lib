import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylCutoff

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.KazhdanPatterson.RankTwoMoments
variable {I : Type} {a b c d : I → ℝ → ℂ} {P : ℝ → I → ℝ → ℂ}

/-- An absolutely summable majorant outside the open unit interval. -/
def HasLineTail (a : I → ℝ → ℂ) : Prop :=
  ∃ p : I → ℝ → ℝ, (∀ i, Integrable (p i)) ∧ (Summable fun i => ∫ t, p i t) ∧
    (∀ i t, 0 ≤ p i t) ∧ ∀ i t, 1 ≤ |t| → ‖a i t‖ ≤ p i t

theorem HasLineTail.add_bound (ha : HasLineTail a) (hb : HasLineTail b)
    (h : ∀ i t, ‖c i t‖ ≤ ‖a i t‖ + ‖b i t‖) : HasLineTail c := by
  obtain ⟨p, hp, hs, hn, he⟩ := ha
  obtain ⟨q, hq, ht, hm, hf⟩ := hb
  refine ⟨fun i t => p i t + q i t, fun i => (hp i).add (hq i), ?_,
    fun i t => add_nonneg (hn i t) (hm i t),
    fun i t h1 => (h i t).trans (add_le_add (he i t h1) (hf i t h1))⟩
  exact (hs.add ht).congr fun i => (integral_add (hp i) (hq i)).symm

private theorem pole_tail_bound {f g : ℝ → ℂ} {t : ℝ} {z : ℂ}
    (hf : ‖f t‖ ≤ ‖z‖) (hg : ‖g t‖ ≤ ‖z‖) (ht : 1 ≤ |t|) (R : ℝ) :
    ‖(π : ℂ) * pairedPole f g R t‖ ≤ ‖z‖ := by
  let w : ℂ := ↑(2 * π * R * t) * Complex.I
  have hw : 2 * (π : ℂ) * Complex.I * R * t = w := by unfold w; push_cast; ring
  have h₁ : ‖Complex.exp w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h₂ : ‖Complex.exp (-w)‖ = 1 := by rw [Complex.exp_neg, norm_inv, h₁, inv_one]
  have he : ‖Complex.exp w * f t - Complex.exp (-w) * g t‖ ≤ 2 * ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, h₁, h₂, one_mul, one_mul, two_mul]
    exact add_le_add hf hg
  rw [pairedPole, hw, norm_mul, norm_div]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, Complex.norm_ofNat]
  rw [← mul_div_assoc, div_le_iff₀ (by have hpos : 0 < |t| := lt_of_lt_of_le one_pos ht; positivity)]
  calc
    _ ≤ π * (2 * ‖z‖) := mul_le_mul_of_nonneg_left he Real.pi_pos.le
    _ ≤ π * (2 * ‖z‖) * |t| := le_mul_of_one_le_right (by positivity) ht
    _ = _ := by ring

/-- On the tail the two pole terms cannot cancel the full increment of the
linear term over a radius interval of length two. -/
theorem DiagonalExpansion.tail (h : DiagonalExpansion P a b c d)
    (hc : ∀ i t, ‖c i t‖ ≤ ‖a i t‖) (hd : ∀ i t, ‖d i t‖ ≤ ‖a i t‖) : HasLineTail a := by
  obtain ⟨R, hr⟩ := eventually_atTop.1 h.2
  have h₁ := hr R le_rfl
  have h₂ := hr (R + 2) (by linarith)
  have hp := h₂.1.sub h₁.1
  refine ⟨fun i t => ‖P (R + 2) i t - P R i t‖, fun i => (hp.2 i).norm, hp.norm_summable,
    fun _ _ => norm_nonneg _, fun i t ht => ?_⟩
  have ht' : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos ht)
  let u (r : ℝ) := (π : ℂ) * pairedPole (c i) (d i) (r / π) t
  have hu (r : ℝ) : ‖u r‖ ≤ ‖a i t‖ := pole_tail_bound (hc i t) (hd i t) ht _
  have he : (4 : ℂ) * a i t = P (R + 2) i t - P R i t + (u R - u (R + 2)) := by
    rw [h₁.2 i t ht', h₂.2 i t ht']
    unfold u
    push_cast
    ring
  have hn := norm_add_le (P (R + 2) i t - P R i t) (u R - u (R + 2))
  rw [← he, norm_mul, Complex.norm_ofNat] at hn
  linarith [hu R, hu (R+2), norm_sub_le (u R) (u (R + 2)), norm_nonneg (a i t)]

/-- Local conditions on a pole numerator, independent of its decay. -/
def PoleLocal (c : I → ℝ → ℂ) : Prop :=
  (Summable fun i => c i 0) ∧ ∃ B : I → ℝ, Summable B ∧
    ∀ i s, |s| ≤ 1 → ‖c i s - c i 0‖ ≤ B i * |s|

theorem PoleLocal.of_finite (hc : ∀ i, ContDiff ℝ 1 (c i)) (S : Finset I)
    (hs : ∀ i, i ∉ S → ∀ t, |t| ≤ 1 → c i t = 0) : PoleLocal c := by
  classical
  choose B hB using fun i => (hc i).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  refine ⟨summable_of_ne_finset_zero (s := S) (fun i hi => hs i hi 0 (by simp)),
    fun i => if i ∈ S then (B i : ℝ) else 0,
    summable_of_ne_finset_zero (s := S) (fun i hi => by simp [hi]), fun i s h => ?_⟩
  by_cases hi : i ∈ S
  · have h' := (hB i).dist_le_mul s (abs_le.mp h) 0 (by simp)
    simpa [dist_eq_norm, Real.norm_eq_abs, hi] using h'
  · simp [hi, hs i hi s h, hs i hi 0 (by simp)]

theorem PoleLocal.numerator (h : PoleLocal c) (hc : ∀ i, Continuous (c i))
    (ht : HasLineTail c) : IsPoleNumerator c := by
  obtain ⟨p, hp, hs, hn, he⟩ := ht
  obtain ⟨h₀, B, hB, hb⟩ := h
  let χ := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hχ : Integrable χ :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  let C (i : I) := ‖c i 0‖ + ‖B i‖
  have hi (i) := (hχ.const_mul (C i)).add (hp i)
  have ha (i t) : ‖c i t‖ ≤ C i * χ t + p i t := by
    by_cases h : |t| ≤ 1
    · have hmem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp h
      rw [show χ t = 1 by simp [χ, hmem], mul_one]
      have h' := (hb i t h).trans ((mul_le_mul_of_nonneg_right (le_abs_self (B i)) (abs_nonneg t)).trans
        (mul_le_of_le_one_right (abs_nonneg _) h))
      unfold C
      rw [Real.norm_eq_abs]
      linarith [norm_le_norm_sub_add (c i t) (c i 0), hn i t]
    · have hmem : t ∉ Icc (-1 : ℝ) 1 := mt abs_le.mpr h
      rw [show χ t = 0 by simp [χ, hmem], mul_zero, zero_add]
      exact he i t (le_of_not_ge h)
  have hr (i) : Integrable (c i) := (hi i).mono' (hc i).aestronglyMeasurable (ae_of_all _ (ha i))
  refine ⟨hr, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    (((h₀.norm.add hB.norm).mul_right (∫ t, χ t)).add hs), h₀, B, hB, hb⟩
  intro i
  refine (integral_mono (hr i).norm (hi i) (ha i)).trans ?_
  rw [integral_add' (hχ.const_mul (C i)) (hp i), integral_const_mul]

variable {A : I → Bool → Bool → ℝ → ℝ → ℂ} {m : ℂ} {F : ℝ → ℂ}

/-- A diagonal pairing with Cauchy–Schwarz bounds for both crossed entries
has an integrable tail. -/
theorem WeylCutoff.tail (h : WeylCutoff A m F)
    (ha : ∀ i b b' t, ‖A i b b' t t‖ ≤ ‖A i false false t t‖) :
    HasLineTail (fun i t => A i false false t t) := by
  obtain ⟨P, hp, -⟩ := h.2.2
  exact hp.tail (fun i => ha i false true) (fun i => ha i true false)

theorem WeylCutoff.numerator (h : WeylCutoff A m F) (x y : Bool)
    (ha : HasLineTail a) (hb : HasLineTail b)
    (he : ∀ i t, ‖A i x y t t‖ ≤ ‖a i t‖ + ‖b i t‖)
    (hl : PoleLocal (fun i t => A i x y t t)) : IsPoleNumerator (fun i t => A i x y t t) :=
  hl.numerator (fun i => (h.1 i x y).continuous.comp (continuous_id.prodMk continuous_id))
    (ha.add_bound hb he)

end Langlands.KazhdanPatterson.RankTwoMoments
