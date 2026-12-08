import Langlands.HarmonicAnalysis.UnitConjugation.IdentityDerivativeChartVolume
import Mathlib.Tactic.NoncommRing

/-! # Charts with a strong derivative at zero in basis coordinates -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open scoped NNReal

variable {F : Type*} [NormedField F]
variable {C : Type*} [Ring C] [Algebra F C]
variable {ι : Type*} [Fintype ι]

/-- Linear maps between coordinate spaces are bounded for the sup norms. -/
theorem exists_norm_linearMap_pi_le {κ : Type*} [Fintype κ]
    (f : (ι → F) →ₗ[F] (κ → F)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a, ‖f a‖ ≤ A * ‖a‖ := by
  classical
  refine ⟨∑ i, ‖f (Pi.single i 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun a => ?_⟩
  have ha : a = ∑ i, a i • (Pi.single i (1 : F) : ι → F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖f a‖ = ‖∑ i, a i • f (Pi.single i 1)‖ := by
        conv_lhs => rw [ha]
        rw [map_sum]
        simp only [map_smul]
    _ ≤ ∑ i, ‖a i • f (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a‖ * ‖f (Pi.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- Linear endomorphisms are bounded in the coordinates of a basis. -/
theorem exists_norm_equivFun_linearMap_le (b : Module.Basis ι F C) (L : C →ₗ[F] C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v, ‖b.equivFun (L v)‖ ≤ A * ‖b.equivFun v‖ := by
  obtain ⟨A, hA, h⟩ := exists_norm_linearMap_pi_le
    (b.equivFun.toLinearMap ∘ₗ L ∘ₗ b.equivFun.symm.toLinearMap)
  refine ⟨A, hA, fun v => ?_⟩
  simpa using h (b.equivFun v)

variable (b : Module.Basis ι F C)

/-- `f` has derivative `L` at `0` with quadratic modulus in the coordinates of `b`: near `0`,
`(f v - f w) - L (v - w)` is bounded by `K · max(|v|, |w|) · |v - w|`. -/
def HasChartDerivative (f : C → C) (L : C →ₗ[F] C) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, ∀ v w : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun w‖ ≤ r →
    ‖b.equivFun ((f v - f w) - L (v - w))‖ ≤
      K * max ‖b.equivFun v‖ ‖b.equivFun w‖ * ‖b.equivFun (v - w)‖

variable {b}

namespace HasChartDerivative

/-- The hypothesis of `exists_unitMeasure_chartImage_eq` is the identity derivative. -/
theorem iff_id {f : C → C} :
    HasChartDerivative b f LinearMap.id ↔
      ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0, ∀ v w : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun w‖ ≤ r →
        ‖b.equivFun ((f v - f w) - (v - w))‖ ≤
          K * max ‖b.equivFun v‖ ‖b.equivFun w‖ * ‖b.equivFun (v - w)‖ := Iff.rfl

/-- Affine maps. -/
theorem affine (L : C →ₗ[F] C) (c : C) : HasChartDerivative b (fun v => c + L v) L := by
  refine ⟨1, one_pos, 0, fun v w _ _ => ?_⟩
  have h : (c + L v - (c + L w)) - L (v - w) = 0 := by rw [map_sub]; abel
  rw [h, map_zero, norm_zero]
  simp

/-- Constant maps. -/
theorem const (c : C) : HasChartDerivative b (fun _ => c) 0 := by
  simpa using affine (b := b) (0 : C →ₗ[F] C) c

/-- Sums. -/
theorem add {f g : C → C} {Lf Lg : C →ₗ[F] C} (hf : HasChartDerivative b f Lf)
    (hg : HasChartDerivative b g Lg) : HasChartDerivative b (fun v => f v + g v) (Lf + Lg) := by
  obtain ⟨r, hr, K, hK⟩ := hf
  obtain ⟨s, hs, K', hK'⟩ := hg
  refine ⟨min r s, lt_min hr hs, K + K', fun v w hv hw => ?_⟩
  have h : (f v + g v - (f w + g w)) - (Lf + Lg) (v - w) =
      ((f v - f w) - Lf (v - w)) + ((g v - g w) - Lg (v - w)) := by
    simp only [LinearMap.add_apply]; abel
  rw [h, map_add]
  refine (norm_add_le _ _).trans ?_
  have h1 := hK v w (hv.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))
  have h2 := hK' v w (hv.trans (min_le_right _ _)) (hw.trans (min_le_right _ _))
  push_cast
  linarith

/-- Values near `0` move linearly. -/
theorem exists_norm_sub_le {f : C → C} {L : C →ₗ[F] C} (hf : HasChartDerivative b f L) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ v : C, ‖b.equivFun v‖ ≤ r →
      ‖b.equivFun (f v - f 0)‖ ≤ B * ‖b.equivFun v‖ := by
  obtain ⟨r, hr, K, hK⟩ := hf
  obtain ⟨A, hA, hL⟩ := exists_norm_equivFun_linearMap_le b L
  refine ⟨r, hr, A + K * r, by positivity, fun v hv => ?_⟩
  have h0 : ‖b.equivFun (0 : C)‖ ≤ r := by simpa using hr.le
  have h := hK v 0 hv h0
  simp only [sub_zero, map_zero, norm_zero] at h
  rw [max_eq_left (norm_nonneg _)] at h
  have hsplit : f v - f 0 = L v + ((f v - f 0) - L v) := by abel
  rw [hsplit, map_add]
  refine (norm_add_le _ _).trans ?_
  have h3 : (K : ℝ) * ‖b.equivFun v‖ * ‖b.equivFun v‖ ≤ K * r * ‖b.equivFun v‖ := by
    have := mul_le_mul_of_nonneg_left hv K.coe_nonneg
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  nlinarith [hL v]

/-- Values near `0` are bounded. -/
theorem exists_norm_le {f : C → C} {L : C →ₗ[F] C} (hf : HasChartDerivative b f L) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : ℝ, 0 ≤ G ∧ ∀ v : C, ‖b.equivFun v‖ ≤ r → ‖b.equivFun (f v)‖ ≤ G := by
  obtain ⟨r, hr, B, hB, h⟩ := hf.exists_norm_sub_le
  refine ⟨r, hr, ‖b.equivFun (f 0)‖ + B * r, by positivity, fun v hv => ?_⟩
  have hsplit : f v = f 0 + (f v - f 0) := by abel
  rw [hsplit, map_add]
  refine (norm_add_le _ _).trans ?_
  have := (h v hv).trans (mul_le_mul_of_nonneg_left hv hB)
  linarith

/-- Precomposition with a linear map. -/
theorem comp_linearMap {f : C → C} {L : C →ₗ[F] C} (hf : HasChartDerivative b f L)
    (P : C →ₗ[F] C) : HasChartDerivative b (fun v => f (P v)) (L ∘ₗ P) := by
  obtain ⟨r, hr, K, hK⟩ := hf
  obtain ⟨A, hA, hP⟩ := exists_norm_equivFun_linearMap_le b P
  refine ⟨r / (A + 1), by positivity, ((K : ℝ) * (A + 1) ^ 2).toNNReal, fun v w hv hw => ?_⟩
  have hA1 : 0 < A + 1 := by linarith
  have hPv : ‖b.equivFun (P v)‖ ≤ (A + 1) * ‖b.equivFun v‖ :=
    (hP v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hPw : ‖b.equivFun (P w)‖ ≤ (A + 1) * ‖b.equivFun w‖ :=
    (hP w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hPd : ‖b.equivFun (P v - P w)‖ ≤ (A + 1) * ‖b.equivFun (v - w)‖ := by
    rw [← map_sub]
    exact (hP _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hrv : (A + 1) * ‖b.equivFun v‖ ≤ r := by
    rw [le_div_iff₀ hA1] at hv; linarith
  have hrw : (A + 1) * ‖b.equivFun w‖ ≤ r := by
    rw [le_div_iff₀ hA1] at hw; linarith
  have h := hK (P v) (P w) (hPv.trans hrv) (hPw.trans hrw)
  rw [← map_sub P] at h
  simp only [LinearMap.coe_comp, Function.comp_apply]
  refine h.trans ?_
  have hmax : max ‖b.equivFun (P v)‖ ‖b.equivFun (P w)‖ ≤
      (A + 1) * max ‖b.equivFun v‖ ‖b.equivFun w‖ := by
    rw [mul_max_of_nonneg _ _ hA1.le]
    exact max_le_max hPv hPw
  rw [map_sub P] at h ⊢
  calc (K : ℝ) * max ‖b.equivFun (P v)‖ ‖b.equivFun (P w)‖ * ‖b.equivFun (P v - P w)‖
      ≤ K * ((A + 1) * max ‖b.equivFun v‖ ‖b.equivFun w‖) * ((A + 1) * ‖b.equivFun (v - w)‖) := by
        gcongr
    _ = _ := by rw [Real.coe_toNNReal _ (by positivity)]; ring

/-- The derivative may be replaced by an equal linear map. -/
theorem of_linearMap_eq {f : C → C} {L L' : C →ₗ[F] C} (hf : HasChartDerivative b f L)
    (h : L = L') : HasChartDerivative b f L' := h ▸ hf

/-- Maps that agree near `0` have the same derivative. -/
theorem congr_of_eqOn {f g : C → C} {L : C →ₗ[F] C} (hf : HasChartDerivative b f L)
    {s : ℝ} (hs : 0 < s) (hfg : ∀ v : C, ‖b.equivFun v‖ ≤ s → f v = g v) :
    HasChartDerivative b g L := by
  obtain ⟨r, hr, K, hK⟩ := hf
  refine ⟨min r s, lt_min hr hs, K, fun v w hv hw => ?_⟩
  rw [← hfg v (hv.trans (min_le_right _ _)), ← hfg w (hw.trans (min_le_right _ _))]
  exact hK v w (hv.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))

/-- The coordinate norm of a sum of four terms. -/
private theorem norm_equivFun_add_four_le (a c d e : C) :
    ‖b.equivFun (a + c + d + e)‖ ≤
      ‖b.equivFun a‖ + ‖b.equivFun c‖ + ‖b.equivFun d‖ + ‖b.equivFun e‖ := by
  simp only [map_add]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
  exact add_le_add (norm_add_le _ _) le_rfl

/-- **Products.** The derivative of `v ↦ f v * g v` is `X ↦ Lf X * g 0 + f 0 * Lg X`. -/
theorem mul {f g : C → C} {Lf Lg : C →ₗ[F] C} (hf : HasChartDerivative b f Lf)
    (hg : HasChartDerivative b g Lg) :
    HasChartDerivative b (fun v => f v * g v)
      (LinearMap.mulRight F (g 0) ∘ₗ Lf + LinearMap.mulLeft F (f 0) ∘ₗ Lg) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_equivFun_mul_le b
  obtain ⟨Af, hAf, hLf⟩ := exists_norm_equivFun_linearMap_le b Lf
  obtain ⟨Ag, hAg, hLg⟩ := exists_norm_equivFun_linearMap_le b Lg
  obtain ⟨r3, hr3, Bf, hBf0, hBf⟩ := hf.exists_norm_sub_le
  obtain ⟨r4, hr4, Bg, hBg0, hBg⟩ := hg.exists_norm_sub_le
  obtain ⟨r5, hr5, Gf, hGf0, hGf⟩ := hf.exists_norm_le
  obtain ⟨r6, hr6, Gg, hGg0, hGg⟩ := hg.exists_norm_le
  obtain ⟨r1, hr1, Kf, hKf⟩ := hf
  obtain ⟨r2, hr2, Kg, hKg⟩ := hg
  set r := min (min r1 r2) (min (min r3 r4) (min r5 r6))
  have hr : 0 < r := lt_min (lt_min hr1 hr2) (lt_min (lt_min hr3 hr4) (lt_min hr5 hr6))
  have hK0 : 0 ≤ M * (Af * Bg + Kf * Gg + Bf * Ag + Gf * Kg) := by positivity
  refine ⟨r, hr, (M * (Af * Bg + Kf * Gg + Bf * Ag + Gf * Kg)).toNNReal, fun v w hv hw => ?_⟩
  have hv1 : ‖b.equivFun v‖ ≤ r1 := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : ‖b.equivFun w‖ ≤ r1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 : ‖b.equivFun v‖ ≤ r2 := hv.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw2 : ‖b.equivFun w‖ ≤ r2 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hv4 : ‖b.equivFun v‖ ≤ r4 :=
    hv.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hw3 : ‖b.equivFun w‖ ≤ r3 :=
    hw.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hw5 : ‖b.equivFun w‖ ≤ r5 :=
    hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv6 : ‖b.equivFun v‖ ≤ r6 :=
    hv.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set m := max ‖b.equivFun v‖ ‖b.equivFun w‖
  set n := ‖b.equivFun (v - w)‖
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hn0 : 0 ≤ n := norm_nonneg _
  have hvm : ‖b.equivFun v‖ ≤ m := le_max_left _ _
  have hwm : ‖b.equivFun w‖ ≤ m := le_max_right _ _
  have hid : (f v * g v - f w * g w) -
      (LinearMap.mulRight F (g 0) ∘ₗ Lf + LinearMap.mulLeft F (f 0) ∘ₗ Lg) (v - w) =
      Lf (v - w) * (g v - g 0) + (f v - f w - Lf (v - w)) * g v +
        (f w - f 0) * Lg (v - w) + f w * (g v - g w - Lg (v - w)) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
    noncomm_ring
  rw [hid]
  refine (norm_equivFun_add_four_le _ _ _ _).trans ?_
  have t1 : ‖b.equivFun (Lf (v - w) * (g v - g 0))‖ ≤ M * Af * Bg * m * n := by
    refine (hM _ _).trans ?_
    calc M * ‖b.equivFun (Lf (v - w))‖ * ‖b.equivFun (g v - g 0)‖
        ≤ M * (Af * n) * (Bg * m) := by
          gcongr
          · exact hLf _
          · exact (hBg v hv4).trans (mul_le_mul_of_nonneg_left hvm hBg0)
      _ = _ := by ring
  have t2 : ‖b.equivFun ((f v - f w - Lf (v - w)) * g v)‖ ≤ M * Kf * Gg * m * n := by
    refine (hM _ _).trans ?_
    calc M * ‖b.equivFun (f v - f w - Lf (v - w))‖ * ‖b.equivFun (g v)‖
        ≤ M * (Kf * m * n) * Gg := by
          gcongr
          · exact hKf v w hv1 hw1
          · exact hGg v hv6
      _ = _ := by ring
  have t3 : ‖b.equivFun ((f w - f 0) * Lg (v - w))‖ ≤ M * Bf * Ag * m * n := by
    refine (hM _ _).trans ?_
    calc M * ‖b.equivFun (f w - f 0)‖ * ‖b.equivFun (Lg (v - w))‖
        ≤ M * (Bf * m) * (Ag * n) := by
          gcongr
          · exact (hBf w hw3).trans (mul_le_mul_of_nonneg_left hwm hBf0)
          · exact hLg _
      _ = _ := by ring
  have t4 : ‖b.equivFun (f w * (g v - g w - Lg (v - w)))‖ ≤ M * Gf * Kg * m * n := by
    refine (hM _ _).trans ?_
    calc M * ‖b.equivFun (f w)‖ * ‖b.equivFun (g v - g w - Lg (v - w))‖
        ≤ M * Gf * (Kg * m * n) := by
          gcongr
          · exact hGf w hw5
          · exact hKg v w hv2 hw2
      _ = _ := by ring
  rw [Real.coe_toNNReal _ hK0]
  nlinarith [t1, t2, t3, t4]

/-- **Inverses near `1`.** Over an ultrametric field, if `f 0 = 1` then `v ↦ Ring.inverse (f v)`
has derivative `-L`. -/
theorem inverse [IsUltrametricDist F] {f : C → C} {L : C →ₗ[F] C}
    (hf : HasChartDerivative b f L) (h0 : f 0 = 1) :
    HasChartDerivative b (fun v => Ring.inverse (f v)) (-L) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_equivFun_mul_le b
  obtain ⟨A, hA0, hL⟩ := exists_norm_equivFun_linearMap_le b L
  obtain ⟨r3, hr3, B, hB0, hB⟩ := hf.exists_norm_sub_le
  obtain ⟨r1, hr1, K, hK⟩ := hf
  set r := min (min r1 r3) (2⁻¹ / (M * B + 1))
  have hr : 0 < r := lt_min (lt_min hr1 hr3) (by positivity)
  -- small values of `f` are units whose inverses act isometrically
  have hsmall : ∀ v : C, ‖b.equivFun v‖ ≤ r → M * ‖b.equivFun (f v - 1)‖ < 1 := by
    intro v hv
    have h1 : ‖b.equivFun (f v - 1)‖ ≤ B * ‖b.equivFun v‖ := by
      rw [← h0]; exact hB v (hv.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : ‖b.equivFun v‖ ≤ 2⁻¹ / (M * B + 1) := hv.trans (min_le_right _ _)
    have h3 : (M * B + 1) * ‖b.equivFun v‖ ≤ 2⁻¹ := by
      rw [le_div_iff₀ (by positivity)] at h2; linarith
    have h4 : M * ‖b.equivFun (f v - 1)‖ ≤ M * (B * ‖b.equivFun v‖) :=
      mul_le_mul_of_nonneg_left h1 hM0
    nlinarith [norm_nonneg (b.equivFun v)]
  have hunit : ∀ v : C, ‖b.equivFun v‖ ≤ r → IsUnit (f v) := by
    intro v hv
    have h := isUnit_one_add_of_norm_equivFun b hM (hsmall v hv)
    rwa [add_sub_cancel] at h
  have hiso : ∀ v : C, ‖b.equivFun v‖ ≤ r → ∀ y : C,
      ‖b.equivFun (Ring.inverse (f v) * y)‖ = ‖b.equivFun y‖ := by
    intro v hv y
    have h := norm_equivFun_one_add_mul b hM (hsmall v hv) (Ring.inverse (f v) * y)
    rw [add_sub_cancel, ← mul_assoc, Ring.mul_inverse_cancel _ (hunit v hv), one_mul] at h
    exact h.symm
  have hG : ∀ v : C, ‖b.equivFun v‖ ≤ r →
      ‖b.equivFun (Ring.inverse (f v))‖ = ‖b.equivFun (1 : C)‖ := by
    intro v hv
    simpa using hiso v hv 1
  have honesub : ∀ v : C, ‖b.equivFun v‖ ≤ r →
      ‖b.equivFun (1 - Ring.inverse (f v))‖ ≤ B * ‖b.equivFun v‖ := by
    intro v hv
    have h : 1 - Ring.inverse (f v) = Ring.inverse (f v) * (f v - f 0) := by
      rw [h0, mul_sub, Ring.inverse_mul_cancel _ (hunit v hv), mul_one]
    rw [h, hiso v hv]
    exact hB v (hv.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set G := ‖b.equivFun (1 : C)‖
  have hK0 : 0 ≤ M * M * B * A * G + M * A * B + M * K * G := by positivity
  refine ⟨r, hr, (M * M * B * A * G + M * A * B + M * K * G).toNNReal, fun v w hv hw => ?_⟩
  have hv1 : ‖b.equivFun v‖ ≤ r1 := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : ‖b.equivFun w‖ ≤ r1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  set gv := Ring.inverse (f v)
  set gw := Ring.inverse (f w)
  set m := max ‖b.equivFun v‖ ‖b.equivFun w‖
  set n := ‖b.equivFun (v - w)‖
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hn0 : 0 ≤ n := norm_nonneg _
  have hvm : ‖b.equivFun v‖ ≤ m := le_max_left _ _
  have hwm : ‖b.equivFun w‖ ≤ m := le_max_right _ _
  have key : gv - gw = gv * (f w - f v) * gw := by
    rw [mul_sub, sub_mul, mul_assoc gv (f w), Ring.mul_inverse_cancel _ (hunit w hw), mul_one,
      Ring.inverse_mul_cancel _ (hunit v hv), one_mul]
  have hid : (gv - gw) - (-L) (v - w) =
      (1 - gv) * L (v - w) * gw + L (v - w) * (1 - gw) - gv * ((f v - f w - L (v - w)) * gw) := by
    rw [key, LinearMap.neg_apply]
    noncomm_ring
  rw [hid, map_sub, map_add]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have t1 : ‖b.equivFun ((1 - gv) * L (v - w) * gw)‖ ≤ M * M * B * A * G * m * n := by
    refine (hM _ _).trans ?_
    rw [hG w hw]
    calc M * ‖b.equivFun ((1 - gv) * L (v - w))‖ * G
        ≤ M * (M * ‖b.equivFun (1 - gv)‖ * ‖b.equivFun (L (v - w))‖) * G := by
          gcongr; exact hM _ _
      _ ≤ M * (M * (B * m) * (A * n)) * G := by
          gcongr
          · exact (honesub v hv).trans (mul_le_mul_of_nonneg_left hvm hB0)
          · exact hL _
      _ = _ := by ring
  have t2 : ‖b.equivFun (L (v - w) * (1 - gw))‖ ≤ M * A * B * m * n := by
    refine (hM _ _).trans ?_
    calc M * ‖b.equivFun (L (v - w))‖ * ‖b.equivFun (1 - gw)‖
        ≤ M * (A * n) * (B * m) := by
          gcongr
          · exact hL _
          · exact (honesub w hw).trans (mul_le_mul_of_nonneg_left hwm hB0)
      _ = _ := by ring
  have t3 : ‖b.equivFun (gv * ((f v - f w - L (v - w)) * gw))‖ ≤ M * K * G * m * n := by
    rw [hiso v hv]
    refine (hM _ _).trans ?_
    rw [hG w hw]
    calc M * ‖b.equivFun (f v - f w - L (v - w))‖ * G ≤ M * (K * m * n) * G := by
          gcongr; exact hK v w hv1 hw1
      _ = _ := by ring
  rw [Real.coe_toNNReal _ hK0]
  nlinarith [t1, t2, t3]

/-- **Transfer along an injective linear map.** Let `j : D → C` be an injective linear map, and
let `φD` and `LD` on `D` correspond near `0` to `f` and `L` on `C` under `j`. If `f` has derivative
`L` in the coordinates of `b`, then `φD` has derivative `LD` in the coordinates of any basis of
`D`. -/
theorem of_injective {D : Type*} [Ring D] [Algebra F D] {κ : Type*} [Fintype κ]
    (bD : Module.Basis κ F D) (j : D →ₗ[F] C) (hj : Function.Injective j) {φD : D → D}
    {LD : D →ₗ[F] D} {f : C → C} {L : C →ₗ[F] C} (hf : HasChartDerivative b f L)
    {s : ℝ} (hs : 0 < s) (hφ : ∀ v : D, ‖bD.equivFun v‖ ≤ s → j (φD v) = f (j v))
    (hL : ∀ v : D, j (LD v) = L (j v)) : HasChartDerivative bD φD LD := by
  classical
  set jc : (κ → F) →ₗ[F] (ι → F) :=
    b.equivFun.toLinearMap ∘ₗ j ∘ₗ bD.equivFun.symm.toLinearMap
  have hjc : Function.Injective jc := by
    intro a a' h
    exact bD.equivFun.symm.injective (hj (b.equivFun.injective h))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective jc (LinearMap.ker_eq_bot.2 hjc)
  obtain ⟨A, hA0, hA⟩ := exists_norm_linearMap_pi_le jc
  obtain ⟨A', hA'0, hA'⟩ := exists_norm_linearMap_pi_le g
  have hup : ∀ v : D, ‖b.equivFun (j v)‖ ≤ A * ‖bD.equivFun v‖ := by
    intro v; simpa [jc] using hA (bD.equivFun v)
  have hdown : ∀ v : D, ‖bD.equivFun v‖ ≤ A' * ‖b.equivFun (j v)‖ := by
    intro v
    have h1 : g (jc (bD.equivFun v)) = bD.equivFun v := by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    have h2 := hA' (jc (bD.equivFun v))
    rw [h1] at h2
    simpa [jc] using h2
  obtain ⟨r, hr, K, hK⟩ := hf
  refine ⟨min s (r / (A + 1)), lt_min hs (by positivity),
    ((A' * K * (A + 1) ^ 2 : ℝ)).toNNReal, fun v w hv hw => ?_⟩
  have hA1 : 0 < A + 1 := by linarith
  have hjv : ‖b.equivFun (j v)‖ ≤ (A + 1) * ‖bD.equivFun v‖ :=
    (hup v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hjw : ‖b.equivFun (j w)‖ ≤ (A + 1) * ‖bD.equivFun w‖ :=
    (hup w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hjd : ‖b.equivFun (j v - j w)‖ ≤ (A + 1) * ‖bD.equivFun (v - w)‖ := by
    rw [← map_sub]
    exact (hup _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hrv : (A + 1) * ‖bD.equivFun v‖ ≤ r := by
    have := hv.trans (min_le_right _ _); rw [le_div_iff₀ hA1] at this; linarith
  have hrw : (A + 1) * ‖bD.equivFun w‖ ≤ r := by
    have := hw.trans (min_le_right _ _); rw [le_div_iff₀ hA1] at this; linarith
  have hE := hK (j v) (j w) (hjv.trans hrv) (hjw.trans hrw)
  have heq : j ((φD v - φD w) - LD (v - w)) = (f (j v) - f (j w)) - L (j v - j w) := by
    rw [map_sub, map_sub, hφ v (hv.trans (min_le_left _ _)), hφ w (hw.trans (min_le_left _ _)),
      hL, map_sub]
  have hmax : max ‖b.equivFun (j v)‖ ‖b.equivFun (j w)‖ ≤
      (A + 1) * max ‖bD.equivFun v‖ ‖bD.equivFun w‖ := by
    rw [mul_max_of_nonneg _ _ hA1.le]
    exact max_le_max hjv hjw
  refine (hdown _).trans ?_
  rw [heq, Real.coe_toNNReal _ (by positivity)]
  calc A' * ‖b.equivFun (f (j v) - f (j w) - L (j v - j w))‖
      ≤ A' * (K * max ‖b.equivFun (j v)‖ ‖b.equivFun (j w)‖ * ‖b.equivFun (j v - j w)‖) :=
        mul_le_mul_of_nonneg_left hE hA'0
    _ ≤ A' * (K * ((A + 1) * max ‖bD.equivFun v‖ ‖bD.equivFun w‖) *
          ((A + 1) * ‖bD.equivFun (v - w)‖)) := by gcongr
    _ = _ := by ring

end HasChartDerivative

/-- **Units near `1` along a linear map.** Over an ultrametric field, for a linear map
`Λ : (κ → F) → C`, the elements `1 + Λ a` with `a` small are units. -/
theorem exists_isUnit_one_add_linearMap [IsUltrametricDist F] {κ : Type*} [Fintype κ]
    (b : Module.Basis ι F C) (Λ : (κ → F) →ₗ[F] C) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : κ → F, ‖a‖ ≤ r → IsUnit (1 + Λ a) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_equivFun_mul_le b
  obtain ⟨A, hA0, hA⟩ := exists_norm_linearMap_pi_le (b.equivFun.toLinearMap ∘ₗ Λ)
  refine ⟨1 / (2 * (M * A + 1)), by positivity, fun a ha => ?_⟩
  refine isUnit_one_add_of_norm_equivFun b hM ?_
  have h1 : ‖b.equivFun (Λ a)‖ ≤ A * ‖a‖ := hA a
  have h2 : (M * A + 1) * ‖a‖ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M * A + 1))).1 ha
    nlinarith
  calc M * ‖b.equivFun (Λ a)‖ ≤ M * (A * ‖a‖) := mul_le_mul_of_nonneg_left h1 hM0
    _ ≤ 1 / 2 := by nlinarith [norm_nonneg a]
    _ < 1 := by norm_num

section Cayley

/-- The Cayley map `Y ↦ (1 + Y/2)(1 - Y/2)⁻¹`, with the inverse totalized by `Ring.inverse`. -/
def cayleyMap (v : C) : C :=
  (1 + (2⁻¹ : F) • v) * Ring.inverse (1 - (2⁻¹ : F) • v)

/-- **The Cayley map has identity derivative** when `2 ≠ 0` in an ultrametric field. -/
theorem hasChartDerivative_cayleyMap [IsUltrametricDist F] (h2 : (2 : F) ≠ 0) :
    HasChartDerivative b (cayleyMap (F := F)) LinearMap.id := by
  have h1 := HasChartDerivative.affine (b := b) ((2⁻¹ : F) • LinearMap.id) 1
  have hd := HasChartDerivative.affine (b := b) (-((2⁻¹ : F) • LinearMap.id)) 1
  have hinv := hd.inverse (by simp)
  have hprod := h1.mul hinv
  refine (hprod.of_linearMap_eq ?_).congr_of_eqOn one_pos fun v _ => ?_
  · ext v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply,
      neg_neg, smul_zero, neg_zero, add_zero, Ring.inverse_one, mul_one, one_mul]
    rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  · simp only [cayleyMap, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_add_neg]

/-- In a product with second factor a field, the first component of `Ring.inverse (a, 1)` is
`Ring.inverse a`. -/
theorem fst_ring_inverse_mk_one {P : Type*} [Ring P] (a : P) :
    (Ring.inverse ((a, 1) : P × F)).1 = Ring.inverse a := by
  by_cases ha : IsUnit a
  · have hu : IsUnit ((a, 1) : P × F) := Prod.isUnit_iff.2 ⟨ha, isUnit_one⟩
    have h1 : Ring.inverse ((a, 1) : P × F) * (a, 1) = 1 := Ring.inverse_mul_cancel _ hu
    have h2 : (Ring.inverse ((a, 1) : P × F)).1 * a = 1 := by
      simpa using congrArg Prod.fst h1
    calc (Ring.inverse ((a, 1) : P × F)).1
        = (Ring.inverse ((a, 1) : P × F)).1 * (a * Ring.inverse a) := by
          rw [Ring.mul_inverse_cancel _ ha, mul_one]
      _ = Ring.inverse a := by rw [← mul_assoc, h2, one_mul]
  · have hu : ¬ IsUnit ((a, 1) : P × F) := fun h => ha (Prod.isUnit_iff.1 h).1
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ ha, Prod.fst_zero]

variable {P : Type*} [Ring P] [Algebra F P]

/-- The Cayley map of `P × F` at `(y, 0)` has first component the Cayley map of `P` at `y`. -/
theorem cayleyMap_mk_zero_fst (y : P) :
    (cayleyMap (F := F) ((y, 0) : P × F)).1 = cayleyMap (F := F) y := by
  have h : (1 : P × F) - (2⁻¹ : F) • ((y, 0) : P × F) = (1 - (2⁻¹ : F) • y, 1) := by
    ext <;> simp
  simp only [cayleyMap]
  rw [h, Prod.fst_mul, fst_ring_inverse_mk_one]
  simp

/-- The Cayley chart of a similitude group, with the multiplier as last coordinate: a tangent
vector `(Z, t)` goes to `((1 + t/2) · cayley(Z - t/2), (1 + t/2)²)`. -/
def similitudeCayley (v : P × F) : P × F :=
  ((1 + v.2 / 2) • cayleyMap (F := F) (v.1 - algebraMap F P (v.2 / 2)), (1 + v.2 / 2) ^ 2)

/-- **The similitude Cayley chart has identity derivative** when `2 ≠ 0` in an ultrametric
field, in the coordinates of any basis of `P × F`. -/
theorem hasChartDerivative_similitudeCayley [IsUltrametricDist F] (h2 : (2 : F) ≠ 0)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ F (P × F)) :
    HasChartDerivative b (similitudeCayley (F := F) (P := P)) LinearMap.id := by
  set LS : (P × F) →ₗ[F] (P × F) :=
    (2⁻¹ : F) • (Algebra.linearMap F (P × F) ∘ₗ LinearMap.snd F P F)
  set LY : (P × F) →ₗ[F] (P × F) := LinearMap.inl F P F ∘ₗ
    (LinearMap.fst F P F - (2⁻¹ : F) • (Algebra.linearMap F P ∘ₗ LinearMap.snd F P F))
  have hS := HasChartDerivative.affine (b := b) LS 1
  have hC := (hasChartDerivative_cayleyMap (b := b) h2).comp_linearMap LY
  have h1 := (HasChartDerivative.const (b := b) ((1, 0) : P × F)).mul (hS.mul hC)
  have h2' := (HasChartDerivative.const (b := b) ((0, 1) : P × F)).mul (hS.mul hS)
  have hsum := h1.add h2'
  refine (hsum.of_linearMap_eq ?_).congr_of_eqOn one_pos fun v _ => ?_
  · have hc0 : cayleyMap (F := F) (0 : P × F) = 1 := by simp [cayleyMap]
    refine LinearMap.ext fun v => ?_
    have hLS : LS v = ((2⁻¹ : F) • algebraMap F P v.2, (2⁻¹ : F) * v.2) := by
      ext <;> simp [LS]
    have hLY : LY v = (v.1 - (2⁻¹ : F) • algebraMap F P v.2, 0) := by
      ext <;> simp [LY]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, hc0, add_zero,
      mul_one, one_mul, zero_add]
    rw [hLS, hLY]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_mul, zero_mul, add_zero, one_mul]
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, zero_add]
  · have hLS : LS v = ((2⁻¹ : F) • algebraMap F P v.2, (2⁻¹ : F) * v.2) := by
      ext <;> simp [LS]
    have hLY : LY v = (v.1 - (2⁻¹ : F) • algebraMap F P v.2, 0) := by
      ext <;> simp [LY]
    rw [hLS, hLY]
    ext
    · simp only [similitudeCayley, Prod.fst_add, Prod.fst_mul, Prod.fst_one,
        one_mul, zero_mul, add_zero, cayleyMap_mk_zero_fst]
      have e1 : algebraMap F P (2⁻¹ * v.2) = (2⁻¹ : F) • algebraMap F P v.2 := by
        rw [map_mul, Algebra.smul_def]
      rw [div_eq_inv_mul, e1, add_mul, one_mul, add_smul, one_smul, smul_mul_assoc,
        ← Algebra.smul_def, smul_smul]
    · simp only [similitudeCayley, Prod.snd_add, Prod.snd_mul, Prod.snd_one,
        zero_mul, zero_add, one_mul]
      ring

end Cayley

section Transport

open MeasureTheory

variable [ProperSpace F] [IsUltrametricDist F]
variable [TopologicalSpace C] [IsTopologicalRing C] [LocallyCompactSpace C]
  [IsModuleTopology F C] [MeasurableSpace C] [BorelSpace C]
  [MeasurableSpace Cˣ] [BorelSpace Cˣ]

/-- **Haar measures on a group isomorphic to the units.** Let `Θ : H ≃ₜ* Cˣ` be a topological
group isomorphism and `φ` a chart with `φ 0 = 1` and identity derivative in the coordinates of
`b`. For all sufficiently small `ρ > 0`, every Haar measure `mH` on `H` is carried by `Θ` to the
multiple `mH(Θ⁻¹ S_ρ) / μ(X_ρ)` of `unitHaarOfAdditive C μ`, where `X_ρ` is the coordinate box of
radius `ρ` and `S_ρ` the set of units `φ v` with `v ∈ X_ρ`. -/
theorem exists_map_eq_smul_unitHaarOfAdditive (b : Module.Basis ι F C) (μ : Measure C)
    [μ.IsAddHaarMeasure] {φ : C → C} (hφ0 : φ 0 = 1) (hφ : HasChartDerivative b φ LinearMap.id)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [IsTopologicalGroup Cˣ] (Θ : H ≃ₜ* Cˣ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ (mH : Measure H) [mH.IsHaarMeasure],
      mH.map Θ = (mH (Θ ⁻¹' {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g}) /
          μ {v : C | ‖b.equivFun v‖ ≤ ρ}) • unitHaarOfAdditive C μ := by
  obtain ⟨r, hr, K, hK⟩ := hφ
  obtain ⟨r₀, hr₀, h⟩ := exists_eq_smul_unitMeasure b μ φ hφ0 hr hK
  refine ⟨r₀, hr₀, fun ρ hρ hρr mH _ => ?_⟩
  have hmap := h ρ hρ hρr (mH.map Θ)
  have hS : (mH.map Θ) {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g} =
      mH (Θ ⁻¹' {g : Cˣ | ∃ v : C, ‖b.equivFun v‖ ≤ ρ ∧ φ v = g}) :=
    Θ.toHomeomorph.toMeasurableEquiv.map_apply _
  rw [hS] at hmap
  exact hmap

end Transport

end Langlands.HarmonicAnalysis.UnitConjugation
