import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A polynomial barrier for symmetric bounded increments -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.ConeBarrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic defining function for a translated cone. -/
def quadratic (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) (X : E) : ℝ :=
  max (t X - L) 0 ^ 2 - ‖y X‖ ^ 2

/-- A nonnegative polynomial on the cone, extended by zero. -/
def barrier (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) (m : ℕ) (X : E) : ℝ :=
  max (quadratic t y L X) 0 ^ (m + 2)

theorem continuous_quadratic (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) :
    Continuous (quadratic t y L) :=
  (((t.continuous.sub continuous_const).max continuous_const).pow 2).sub (y.continuous.norm.pow 2)

theorem continuous_barrier (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) (m : ℕ) :
    Continuous (barrier t y L m) :=
  ((continuous_quadratic t y L).max continuous_const).pow _

theorem barrier_nonneg (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) (m : ℕ) (X : E) :
    0 ≤ barrier t y L m X :=
  pow_nonneg (le_max_right _ _) _

theorem barrier_pos_iff (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) (L : ℝ) (m : ℕ) (X : E) :
    0 < barrier t y L m X ↔ 0 < quadratic t y L X := by
  by_cases h : 0 < quadratic t y L X
  · simp only [barrier, max_eq_left h.le, h, pow_pos]
  · simp [barrier, max_eq_right (le_of_not_gt h), h]

theorem axial_pos_of_quadratic_pos {t : E →L[ℝ] ℝ} {y : E →L[ℝ] E} {L : ℝ} {X : E}
    (h : 0 < quadratic t y L X) : 0 < t X - L := by
  by_contra! hL
  simp only [quadratic, max_eq_right hL, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_sub] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) h

theorem transverse_lt_of_quadratic_pos {t : E →L[ℝ] ℝ} {y : E →L[ℝ] E} {L : ℝ} {X : E}
    (h : 0 < quadratic t y L X) : ‖y X‖ < t X - L := by
  have hs := axial_pos_of_quadratic_pos h
  rw [quadratic, max_eq_left hs.le, sub_pos] at h
  exact (sq_lt_sq₀ (norm_nonneg _) hs.le).mp h

private theorem pow_max_tangent (m : ℕ) {x u : ℝ} (hx : 0 ≤ x) :
    x ^ (m + 2) + (↑m + 2) * x ^ (m + 1) * u ≤ max (x + u) 0 ^ (m + 2) := by
  by_cases hu : 0 ≤ x + u
  · have hb := pow_add_mul_le_add_pow hx (by linarith : 0 ≤ 2 * x + u) (m + 2)
    simpa only [max_eq_left hu, Nat.cast_add, Nat.cast_ofNat,
      show m + 2 - 1 = m + 1 by omega] using hb
  · rw [max_eq_right (le_of_not_ge hu), zero_pow (by omega : m + 2 ≠ 0), pow_succ x (m + 1)]
    have h : (↑m + 2 : ℝ) * u ≤ u := by
      have hu' : u ≤ 0 := by linarith [lt_of_not_ge hu]
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (↑m + 1 : ℝ)) hu'
      linarith
    calc
      _ = x ^ (m + 1) * (x + (↑m + 2) * u) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx _) (by linarith [lt_of_not_ge hu])

private def quadraticCoefficient (m : ℕ) : ℝ :=
  (↑m + 1) * (↑m + 2) / 2

private theorem quadraticCoefficient_nonneg (m : ℕ) : 0 ≤ quadraticCoefficient m := by
  unfold quadraticCoefficient
  positivity

private theorem pow_add_quadratic (m : ℕ) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x ^ (m + 2) + (↑m + 2) * x ^ (m + 1) * u +
      quadraticCoefficient m * x ^ m * u ^ 2 ≤ (x + u) ^ (m + 2) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, quadraticCoefficient]
    ring_nf
    rfl
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_right ih (add_nonneg hx hu)
    rw [← pow_succ] at hh
    refine le_trans ?_ hh
    simp only [Nat.cast_add, Nat.cast_one, pow_succ x, quadraticCoefficient]
    have h := mul_nonneg (quadraticCoefficient_nonneg m)
      (mul_nonneg (pow_nonneg hx m) (pow_nonneg hu 3))
    unfold quadraticCoefficient at h
    nlinarith only [h]

private theorem pow_max_average (m : ℕ) {x u : ℝ} (hx : 0 ≤ x) :
    x ^ (m + 2) ≤ (max (x + u) 0 ^ (m + 2) + max (x - u) 0 ^ (m + 2)) / 2 := by
  have hp := pow_max_tangent m (u := u) hx
  have hm := pow_max_tangent m (u := -u) hx
  rw [← sub_eq_add_neg] at hm
  linarith

private theorem pow_max_average_quadratic (m : ℕ) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x ^ (m + 2) + quadraticCoefficient m * x ^ m * u ^ 2 / 2 ≤
      (max (x + u) 0 ^ (m + 2) + max (x - u) 0 ^ (m + 2)) / 2 := by
  have hp := pow_add_quadratic m hx hu
  have hm := pow_max_tangent m (u := -u) hx
  rw [← sub_eq_add_neg] at hm
  rw [max_eq_left (add_nonneg hx hu)]
  linarith

private theorem squared_positive_part_tangent {s a : ℝ} (hs : 0 ≤ s) :
    s ^ 2 + 2 * s * a ≤ max (s + a) 0 ^ 2 := by
  simpa only [Nat.cast_zero, zero_add, pow_one] using pow_max_tangent 0 (u := a) hs

private theorem quadratic_add_lower (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) {L : ℝ}
    {X : E} (h : 0 < quadratic t y L X) (u : E) :
    quadratic t y L X - ‖y u‖ ^ 2 +
      2 * ((t X - L) * t u - ⟪y X, y u⟫_ℝ) ≤ quadratic t y L (X + u) := by
  have hs := axial_pos_of_quadratic_pos h
  have ha := squared_positive_part_tangent (a := t u) hs.le
  rw [quadratic, quadratic, map_add, map_add, norm_add_sq_real, max_eq_left hs.le]
  rw [show t X + t u - L = t X - L + t u by ring]
  linarith

private theorem quadratic_add_good (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E) {L δ : ℝ}
    {X u : E} (h : 0 < quadratic t y L X) (hδ : 0 < δ)
    (ht : δ ≤ t u) (hy : ‖y u‖ ≤ δ / 2) :
    δ * (t X - L) ≤ 2 * ((t X - L) * t u - ⟪y X, y u⟫_ℝ) ∧
      quadratic t y L X + δ * (t X - L) ≤ quadratic t y L (X + u) := by
  have hs := axial_pos_of_quadratic_pos h
  have hnorm := (transverse_lt_of_quadratic_pos h).le
  have hi := (real_inner_le_norm (y X) (y u)).trans
    (mul_le_mul hnorm hy (norm_nonneg _) hs.le)
  have hst := mul_le_mul_of_nonneg_left ht hs.le
  have hlin : δ * (t X - L) ≤ 2 * ((t X - L) * t u - ⟪y X, y u⟫_ℝ) := by linarith
  have hsq : ‖y u‖ ^ 2 ≤ (t u) ^ 2 := by
    gcongr
    linarith
  refine ⟨hlin, ?_⟩
  rw [quadratic, quadratic, map_add, map_add, norm_add_sq_real,
    max_eq_left hs.le, max_eq_left (show 0 ≤ t X + t u - L by linarith)]
  nlinarith only [hlin, hsq]

variable {K : Type*} [MeasurableSpace K] {μ : Measure K}

private theorem weighted_average_lower {U : Set K} (hU : MeasurableSet U)
    {w F : K → ℝ} (hw : Integrable w μ) (hw₀ : ∀ k, 0 ≤ w k)
    (hw₁ : ∫ k, w k ∂μ = 1) (hF : Integrable (fun k => w k * F k) μ)
    {b g : ℝ} (hb : ∀ k, b ≤ F k) (hg : ∀ k ∈ U, b + g ≤ F k) :
    b + (∫ k in U, w k ∂μ) * g ≤ ∫ k, w k * F k ∂μ := by
  let l (k : K) := b * w k + g * U.indicator w k
  have h₁ : Integrable (fun k => b * w k) μ := hw.const_mul _
  have h₂ : Integrable (fun k => g * U.indicator w k) μ := (hw.indicator hU).const_mul _
  have he : (∫ k, l k ∂μ) = b + (∫ k in U, w k ∂μ) * g := by
    rw [show (fun k => l k) = (fun k => b * w k + g * U.indicator w k) from rfl,
      integral_add h₁ h₂, integral_const_mul, integral_const_mul, hw₁, mul_one,
      integral_indicator hU, mul_comm g]
  rw [← he]
  apply integral_mono (h₁.add h₂) hF
  intro k
  change l k ≤ w k * F k
  by_cases hk : k ∈ U
  · simp only [l, indicator_of_mem hk, ← add_mul, mul_comm (w k)]
    exact mul_le_mul_of_nonneg_right (hg k hk) (hw₀ k)
  · simp only [l, indicator_of_notMem hk, mul_zero, add_zero, mul_comm (w k)]
    exact mul_le_mul_of_nonneg_right (hb k) (hw₀ k)

private theorem half_power_le_sub_power (m : ℕ) {q M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) (h : 2 * (↑m + 2) * M ≤ q) :
    q ^ m / 2 ≤ (q - M) ^ m := by
  have hqm : M ≤ q := by nlinarith only [h, hM, mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) hM]
  have hfrac : (m : ℝ) * (M / q) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    linarith only [h, hM]
  have hj : -2 ≤ -(M / q) := by linarith [(div_le_one hq).2 hqm]
  calc
    q ^ m / 2 ≤ q ^ m * (1 + (m : ℝ) * -(M / q)) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
      linarith
    _ ≤ q ^ m * (1 + -(M / q)) ^ m :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow hj m) (pow_nonneg hq.le _)
    _ = (q - M) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring

variable [TopologicalSpace K] [BorelSpace K] [CompactSpace K] [IsFiniteMeasure μ]

set_option maxHeartbeats 600000 in
theorem exists_barrier_submean (t : E →L[ℝ] ℝ) (y : E →L[ℝ] E)
    {U : Set K} (hU : MeasurableSet U)
    (u : K → E) (hu : Continuous u) (w : K → ℝ) (hw : Continuous w)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∫ k, w k ∂μ = 1) (ha : 0 < ∫ k in U, w k ∂μ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hbound : ∀ k, ‖y (u k)‖ ^ 2 ≤ M)
    (hgood : ∀ k ∈ U, δ ≤ t (u k) ∧ ‖y (u k)‖ ≤ δ / 2) :
    ∃ m : ℕ, ∀ {L : ℝ} (_ : 0 ≤ L) {X : E} (_ : 0 < quadratic t y L X),
      (1 + ((1 + t X) ^ 2)⁻¹) * barrier t y L m X ≤
        ∫ k, w k * ((barrier t y L m (X + u k) + barrier t y L m (X + -u k)) / 2) ∂μ := by
  let a := ∫ k in U, w k ∂μ
  change 0 < a at ha
  have hac : 0 < a * δ ^ 2 / 8 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * M + 1) / (a * δ ^ 2 / 8))
  let p : ℝ := ↑m + 2
  let c := quadraticCoefficient m
  have hp : 1 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc : 0 ≤ c := quadraticCoefficient_nonneg m
  have hcoef : p * (2 * M + 1) ≤ a * c * δ ^ 2 / 4 := by
    calc
      _ ≤ p * ((a * δ ^ 2 / 8) * (↑m + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith only [(div_lt_iff₀ hac).mp hm, hac]
      _ = _ := by dsimp [p, c, quadraticCoefficient]; ring
  refine ⟨m, ?_⟩
  intro L hL X hq
  let q := quadratic t y L X
  let s := t X - L
  change 0 < q at hq
  have hs : 0 < s := axial_pos_of_quadratic_pos hq
  have ht : 0 ≤ t X := by dsimp [s] at hs; linarith
  have hqs : q ≤ s ^ 2 := by
    dsimp only [q, quadratic]
    rw [max_eq_left hs.le]
    exact sub_le_self _ (sq_nonneg _)
  have hqt : q ≤ (1 + t X) ^ 2 := hqs.trans
    ((sq_le_sq₀ hs.le (by linarith)).mpr (by dsimp [s]; linarith))
  have hB : barrier t y L m X = q ^ (m + 2) := by
    change (max q 0) ^ (m + 2) = _
    rw [max_eq_left hq.le]
  let B := barrier t y L m
  let F (k : K) := (B (X + u k) + B (X + -u k)) / 2
  have hBcont : Continuous B := continuous_barrier t y L m
  have hF : Integrable (fun k => w k * F k) μ :=
    (hw.mul (((hBcont.comp (continuous_const.add hu)).add
      (hBcont.comp (continuous_const.add hu.neg))).div_const _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hwint := hw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change (1 + ((1 + t X) ^ 2)⁻¹) * B X ≤ ∫ k, w k * F k ∂μ
  change B X = _ at hB
  rw [hB]
  by_cases hlarge : 2 * p * M ≤ q
  · let x := q - M
    have hx : 0 ≤ x := by dsimp [x]; nlinarith only [hlarge, hM, mul_nonneg (sub_nonneg.mpr hp) hM.le]
    have hxbase : q ^ (m + 2) - p * M * q ^ (m + 1) ≤ x ^ (m + 2) := by
      have hb := pow_add_mul_le_add_pow hq.le (b := -M) (by linarith : 0 ≤ 2 * q + -M) (m + 2)
      simp only [show m + 2 - 1 = m + 1 by omega, Nat.cast_add, Nat.cast_ofNat,
        ← sub_eq_add_neg] at hb
      dsimp only [p, x]
      linarith only [hb]
    have hxpow : q ^ m / 2 ≤ x ^ m := half_power_le_sub_power m hq hM.le hlarge
    let v (k : K) := 2 * (s * t (u k) - ⟪y X, y (u k)⟫_ℝ)
    have hadd (u' : E) (hu' : ‖y u'‖ ^ 2 ≤ M) :
        x + 2 * (s * t u' - ⟪y X, y u'⟫_ℝ) ≤ quadratic t y L (X + u') := by
      dsimp only [x, q, s]
      linarith only [quadratic_add_lower t y hq u', hu']
    have hFbound (k : K) :
        ((max (x + v k) 0) ^ (m + 2) + (max (x - v k) 0) ^ (m + 2)) / 2 ≤ F k := by
      have hplus := hadd (u k) (hbound k)
      have hneg : ‖y (-u k)‖ ^ 2 ≤ M := by simpa only [map_neg, norm_neg] using hbound k
      have hm := hadd (-u k) hneg
      simp only [map_neg, inner_neg_right] at hm
      have hminus : x - v k ≤ quadratic t y L (X + -u k) := by dsimp only [v]; linarith
      exact div_le_div_of_nonneg_right (add_le_add
        (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hplus le_rfl) _)
        (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hminus le_rfl) _)) (by norm_num)
    have hb (k : K) : x ^ (m + 2) ≤ F k := (pow_max_average m hx).trans (hFbound k)
    have hg (k : K) (hk : k ∈ U) :
        x ^ (m + 2) + c * x ^ m * (δ * s) ^ 2 / 2 ≤ F k := by
      have hvg : δ * s ≤ v k :=
        (quadratic_add_good t y hq hδ (hgood k hk).1 (hgood k hk).2).1
      have hδs : 0 ≤ δ * s := mul_nonneg hδ.le hs.le
      have hv := hδs.trans hvg
      calc
        _ ≤ x ^ (m + 2) + c * x ^ m * (v k) ^ 2 / 2 := by gcongr
        _ ≤ _ := (pow_max_average_quadratic m hx hv).trans (hFbound k)
    have hI := weighted_average_lower hU hwint hw₀ hw₁ hF hb hg
    change x ^ (m + 2) + a * (c * x ^ m * (δ * s) ^ 2 / 2) ≤ _ at hI
    have hgain :
        (a * c * δ ^ 2 / 4) * q ^ (m + 1) ≤ a * (c * x ^ m * (δ * s) ^ 2 / 2) := by
      calc
        _ = (a * c * δ ^ 2 / 2) * (q ^ m / 2 * q) := by rw [pow_succ]; ring
        _ ≤ (a * c * δ ^ 2 / 2) * (x ^ m * s ^ 2) := by gcongr
        _ = _ := by ring
    have hbig : p * M + 1 ≤ a * c * δ ^ 2 / 4 := by
      nlinarith only [hcoef, hp, hM, mul_nonneg (sub_nonneg.mpr hp) hM.le]
    have hbonus := mul_le_mul_of_nonneg_right hbig (pow_nonneg hq.le (m + 1))
    have hrelative : ((1 + t X) ^ 2)⁻¹ * q ^ (m + 2) ≤ q ^ (m + 1) := by
      rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (1 + t X) ^ 2),
        pow_succ q (m + 1)]
      exact mul_le_mul_of_nonneg_left hqt (pow_nonneg hq.le _)
    rw [add_mul, one_mul]
    linarith only [hrelative, hI, hxbase, hgain, hbonus]
  · have hb (k : K) : 0 ≤ F k :=
      div_nonneg (add_nonneg (barrier_nonneg t y L m _) (barrier_nonneg t y L m _)) (by norm_num)
    have hg (k : K) (hk : k ∈ U) : 0 + c * q ^ m * (δ * s) ^ 2 / 2 ≤ F k := by
      have hgood' := (quadratic_add_good t y hq hδ (hgood k hk).1 (hgood k hk).2).2
      have hδs : 0 ≤ δ * s := mul_nonneg hδ.le hs.le
      have hnear : (q + δ * s) ^ (m + 2) ≤ B (X + u k) :=
        pow_le_pow_left₀ (add_nonneg hq.le hδs) (hgood'.trans (le_max_left _ _)) _
      have hpow := pow_add_quadratic m hq.le hδs
      have h₁ : 0 ≤ q ^ (m + 2) := pow_nonneg hq.le _
      have h₂ : 0 ≤ (↑m + 2 : ℝ) * q ^ (m + 1) * (δ * s) := by positivity
      have h₃ : 0 ≤ B (X + -u k) := barrier_nonneg t y L m _
      dsimp only [F]
      linarith only [hnear, hpow, h₁, h₂, h₃]
    have hI := weighted_average_lower hU hwint hw₀ hw₁ hF hb hg
    change 0 + a * (c * q ^ m * (δ * s) ^ 2 / 2) ≤ _ at hI
    have hgain :
        (a * c * δ ^ 2 / 2) * q ^ (m + 1) ≤ a * (c * q ^ m * (δ * s) ^ 2 / 2) := by
      calc
        _ = (a * c * δ ^ 2 / 2) * (q ^ m * q) := by rw [pow_succ q m]
        _ ≤ (a * c * δ ^ 2 / 2) * (q ^ m * s ^ 2) := by gcongr
        _ = _ := by ring
    have hsize : 2 * q ≤ a * c * δ ^ 2 / 2 := by
      linarith only [lt_of_not_ge hlarge, hcoef, hp]
    have htwo : 2 * q ^ (m + 2) ≤ a * (c * q ^ m * (δ * s) ^ 2 / 2) := by
      calc
        _ = (2 * q) * q ^ (m + 1) := by rw [pow_succ q (m + 1)]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hsize (pow_nonneg hq.le _)).trans hgain
    have hinv : ((1 + t X) ^ 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      nlinarith only [ht, sq_nonneg (t X)]
    calc
      _ ≤ 2 * q ^ (m + 2) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq.le _)
      _ ≤ _ := htwo.trans (by simpa only [zero_add] using hI)

end Langlands.RealReductive.ConeBarrier
