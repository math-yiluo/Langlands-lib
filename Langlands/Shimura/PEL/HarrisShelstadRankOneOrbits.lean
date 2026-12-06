import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.Analysis.Real.Sqrt

/-! # The real discriminant orbits for the signature `(1,1)` block -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" => ↥(signatureUnitary 2 1)
local notation "adj" => signatureAdjoint 2 1

/-- The trace-zero matrix obtained from a skew-adjoint element by multiplication by `-i`. -/
def rankOneJHermitian (x : ℝ) (z : ℂ) : Mat :=
  !![(x : ℂ), z; -star z, -(x : ℂ)]

/-- Conjugacy by the multiplier-one unitary group of signature `(1,1)`. -/
def RankOneUnitaryConj (X Y : Mat) : Prop :=
  ∃ g : U, g.val.val * X * (g.val⁻¹).val = Y

/-- The two elliptic sheets and the split level set of the rank-one discriminant. -/
def HarrisShelstadRankOneOrbitStatement : Prop :=
  (∀ (t x : ℝ) (z : ℂ), t ≠ 0 →
    (RankOneUnitaryConj (rankOneJHermitian t 0) (rankOneJHermitian x z) ↔
      x ^ 2 - Complex.normSq z = t ^ 2 ∧ 1 ≤ x / t)) ∧
  (∀ (t x : ℝ) (z : ℂ), 0 < t →
    (RankOneUnitaryConj (rankOneJHermitian 0 t) (rankOneJHermitian x z) ↔
      x ^ 2 - Complex.normSq z = -(t ^ 2)))

private theorem signatureMatrix_two_one : signatureMatrix 2 1 = (!![1, 0; 0, -1] : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [signatureMatrix]

private theorem adj_entries (X : Mat) :
    adj X = !![star (X 0 0), -star (X 1 0); -star (X 0 1), star (X 1 1)] := by
  rw [signatureAdjoint_eq, signatureMatrix_two_one, eta_fin_two Xᴴ]
  simp [conjTranspose_apply]

private def unitaryOfAdjoint (X : Mat) (h₁ : X * adj X = 1) (h₂ : adj X * X = 1) : U :=
  ⟨⟨X, adj X, h₁, h₂⟩, (AlgebraInvolution.mem_unitary_iff adj _).mpr h₁⟩

private theorem inverse_val (g : U) : (g.val⁻¹).val = adj g.val.val := by
  have hg := (AlgebraInvolution.mem_unitary_iff adj g.val).mp g.property
  rw [← mul_one (g.val⁻¹).val, ← hg, ← mul_assoc, Units.inv_mul, one_mul]

private theorem rankOneUnitaryConj_trans {X Y Z : Mat} (h₁ : RankOneUnitaryConj X Y)
    (h₂ : RankOneUnitaryConj Y Z) : RankOneUnitaryConj X Z := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨b * a, ?_⟩
  change (b.val * a.val).val * X * ((b.val * a.val)⁻¹).val = Z
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← hb, ← ha]
  simp only [mul_assoc]

private theorem rankOneJHermitian_det (x : ℝ) (z : ℂ) :
    (rankOneJHermitian x z).det = -(↑(x ^ 2 - Complex.normSq z) : ℂ) := by
  rw [rankOneJHermitian, det_fin_two_of, mul_neg, mul_neg,
    show star z = starRingEnd ℂ z from rfl, Complex.mul_conj]
  push_cast
  ring

private theorem disc_eq_of_conj {x y : ℝ} {z w : ℂ}
    (h : RankOneUnitaryConj (rankOneJHermitian x z) (rankOneJHermitian y w)) :
    y ^ 2 - Complex.normSq w = x ^ 2 - Complex.normSq z := by
  obtain ⟨g, hg⟩ := h
  have hunit : g.val.val.det * (g.val⁻¹).val.det = 1 := by rw [← det_mul, Units.mul_inv, det_one]
  have hd := congrArg det hg
  rw [det_mul, det_mul, mul_right_comm, hunit, one_mul,
    rankOneJHermitian_det, rankOneJHermitian_det] at hd
  exact Complex.ofReal_injective (neg_injective hd.symm)

private def boostMatrix (a b : ℝ) : Mat :=
  !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)]

private theorem adj_boost (a b : ℝ) : adj (boostMatrix a b) = boostMatrix a (-b) := by
  simp [boostMatrix, adj_entries]

private theorem boost_inverse {a b : ℝ} (h : a ^ 2 - b ^ 2 = 1) :
    boostMatrix a b * boostMatrix a (-b) = 1 := by
  have hc : (a : ℂ) * a - (b : ℂ) * b = 1 := by exact_mod_cast (by simpa [pow_two] using h)
  have hd : -((b : ℂ) * b) + (a : ℂ) * a = 1 := by
    simpa only [sub_eq_add_neg, add_comm] using hc
  rw [boostMatrix, boostMatrix, mul_fin_two, one_fin_two]
  simp [hc, hd, mul_comm, ← sub_eq_add_neg]

private theorem boost_conjugates (a b : ℝ) (hab : a ^ 2 - b ^ 2 = 1) (x r : ℝ) :
    RankOneUnitaryConj (rankOneJHermitian x r)
      (rankOneJHermitian ((a ^ 2 + b ^ 2) * x - (2 * a * b) * r)
        (((a ^ 2 + b ^ 2) * r - (2 * a * b) * x : ℝ) : ℂ)) := by
  have h₁ : boostMatrix a b * adj (boostMatrix a b) = 1 := by
    rw [adj_boost, boost_inverse hab]
  have h₂ : adj (boostMatrix a b) * boostMatrix a b = 1 := by
    rw [adj_boost]
    simpa using boost_inverse (a := a) (b := -b) (by simpa using hab)
  refine ⟨unitaryOfAdjoint _ h₁ h₂, ?_⟩
  change boostMatrix a b * rankOneJHermitian x r * adj (boostMatrix a b) = _
  rw [adj_boost]
  simp only [boostMatrix, rankOneJHermitian, Complex.star_def, Complex.conj_ofReal, mul_fin_two]
  push_cast
  ext i j
  fin_cases i <;> fin_cases j <;> simp [of_apply] <;> ring_nf

private theorem phase_conjugates {p : ℂ} (hp : p * starRingEnd ℂ p = 1) (x : ℝ) (z : ℂ) :
    RankOneUnitaryConj (rankOneJHermitian x z) (rankOneJHermitian x (p * z)) := by
  let M : Mat := !![p, 0; 0, 1]
  have hs : adj M = !![starRingEnd ℂ p, 0; 0, 1] := by simp [M, adj_entries]
  have h₁ : M * adj M = 1 := by simp [M, hs, one_fin_two, hp]
  have h₂ : adj M * M = 1 := by
    have hp' : starRingEnd ℂ p * p = 1 := (mul_comm _ _).trans hp
    simp [M, hs, one_fin_two, hp']
  refine ⟨unitaryOfAdjoint M h₁ h₂, ?_⟩
  change M * rankOneJHermitian x z * adj M = _
  rw [hs]
  have hpx : p * ((x : ℂ) * starRingEnd ℂ p) = (x : ℂ) := by
    rw [mul_left_comm p, hp, mul_one]
  simp [M, rankOneJHermitian, mul_assoc, hpx, star_mul]

private theorem exists_phase (z : ℂ) :
    ∃ p : ℂ, p * starRingEnd ℂ p = 1 ∧ p * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · exact ⟨1, by simp [hz]⟩
  let p := z / (‖z‖ : ℂ)
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpn : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self hzn]
  refine ⟨p, ?_, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzn)⟩
  simp [Complex.mul_conj', hpn]

private theorem exists_boost {u v : ℝ} (hu : 1 ≤ u) (hv : u ^ 2 - v ^ 2 = 1) :
    ∃ a b : ℝ, a ^ 2 - b ^ 2 = 1 ∧ a ^ 2 + b ^ 2 = u ∧ 2 * a * b = v := by
  let a := Real.sqrt ((u + 1) / 2)
  have ha : 0 < a := Real.sqrt_pos_of_pos (by linarith)
  have ha₂ : a ^ 2 = (u + 1) / 2 := Real.sq_sqrt (by linarith)
  let b := v / (2 * a)
  have hab : 2 * a * b = v := mul_div_cancel₀ _ (by positivity)
  have hb₂ : b ^ 2 = (u - 1) / 2 := by
    apply mul_left_cancel₀ (show (2 * a) ^ 2 ≠ 0 by positivity)
    calc
      (2 * a) ^ 2 * b ^ 2 = (2 * a * b) ^ 2 := by ring
      _ = v ^ 2 := by rw [hab]
      _ = (2 * a) ^ 2 * ((u - 1) / 2) := by rw [mul_pow, ha₂]; nlinarith
  exact ⟨a, b, by linarith, by linarith, hab⟩

private theorem axial_ratio_ge_one {t x : ℝ} {z : ℂ} (ht : t ≠ 0)
    (h : RankOneUnitaryConj (rankOneJHermitian t 0) (rankOneJHermitian x z)) :
    1 ≤ x / t := by
  obtain ⟨g, hg⟩ := h
  let a := g.val.val 0 0
  let b := g.val.val 0 1
  have hunit := congrArg (fun M : Mat => M 0 0)
    ((AlgebraInvolution.mem_unitary_iff adj g.val).mp g.property)
  have hrow : Complex.normSq a - Complex.normSq b = 1 := by
    change (g.val.val * adj g.val.val) 0 0 = (1 : Mat) 0 0 at hunit
    rw [adj_entries, mul_apply, Fin.sum_univ_two] at hunit
    change a * starRingEnd ℂ a + b * -(starRingEnd ℂ b) = (1 : ℂ) at hunit
    rw [mul_neg, Complex.mul_conj, Complex.mul_conj, ← sub_eq_add_neg,
      ← Complex.ofReal_sub, ← Complex.ofReal_one] at hunit
    exact Complex.ofReal_injective hunit
  have hx := congrArg (fun M : Mat => M 0 0) hg
  change (g.val.val * rankOneJHermitian t 0 * (g.val⁻¹).val) 0 0 = (x : ℂ) at hx
  rw [inverse_val, adj_entries, mul_apply, Fin.sum_univ_two,
    mul_apply, Fin.sum_univ_two, mul_apply, Fin.sum_univ_two] at hx
  change (a * (t : ℂ) + b * -star (0 : ℂ)) * starRingEnd ℂ a +
    (a * 0 + b * -(t : ℂ)) * -(starRingEnd ℂ b) = (x : ℂ) at hx
  simp only [star_zero, neg_zero, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg] at hx
  rw [mul_right_comm a (t : ℂ), mul_right_comm b (t : ℂ),
    Complex.mul_conj, Complex.mul_conj, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul] at hx
  have hx' : Complex.normSq a + Complex.normSq b = x / t := by
    exact (eq_div_iff ht).mpr (Complex.ofReal_injective hx)
  rw [← hx']
  linarith [Complex.normSq_nonneg b]

theorem harrisShelstadRankOneOrbits : HarrisShelstadRankOneOrbitStatement := by
  constructor
  · intro t x z ht
    constructor
    · intro h
      refine ⟨?_, axial_ratio_ge_one ht h⟩
      simpa using disc_eq_of_conj h
    · rintro ⟨hq, hux⟩
      let r := ‖z‖
      have hq' : x ^ 2 - r ^ 2 = t ^ 2 := by
        simpa [r, Complex.normSq_eq_norm_sq] using hq
      have huv : (x / t) ^ 2 - (-r / t) ^ 2 = 1 := by
        rw [div_pow, div_pow, neg_sq, ← sub_div, hq', div_self (pow_ne_zero _ ht)]
      obtain ⟨a, b, hab, hs, hp⟩ := exists_boost hux huv
      obtain ⟨p, hpu, hpz⟩ := exists_phase z
      have h := boost_conjugates a b hab t 0
      have hx : (a ^ 2 + b ^ 2) * t - (2 * a * b) * 0 = x := by
        rw [hs, mul_zero, sub_zero, div_mul_cancel₀ _ ht]
      have hr : (a ^ 2 + b ^ 2) * 0 - (2 * a * b) * t = r := by
        rw [hp, mul_zero, zero_sub, div_mul_cancel₀ _ ht, neg_neg]
      rw [hx, hr] at h
      exact rankOneUnitaryConj_trans h (by simpa [r, hpz] using phase_conjugates hpu x (r : ℂ))
  · intro t x z ht
    constructor
    · intro h
      simpa [Complex.normSq_ofReal, pow_two] using disc_eq_of_conj h
    · intro hq
      let r := ‖z‖
      have hq' : r ^ 2 - x ^ 2 = t ^ 2 := by
        rw [Complex.normSq_eq_norm_sq] at hq
        dsimp only [r]
        linarith
      have htr : t ≤ r := by
        by_contra! h
        nlinarith [sq_nonneg x, mul_pos (sub_pos.mpr h) (show 0 < t + r by positivity)]
      have hux : 1 ≤ r / t := (le_div_iff₀ ht).mpr (by simpa)
      have huv : (r / t) ^ 2 - (-x / t) ^ 2 = 1 := by
        rw [div_pow, div_pow, neg_sq, ← sub_div, hq', div_self (pow_ne_zero _ ht.ne')]
      obtain ⟨a, b, hab, hs, hp⟩ := exists_boost hux huv
      obtain ⟨p, hpu, hpz⟩ := exists_phase z
      have h := boost_conjugates a b hab 0 t
      have hx : (a ^ 2 + b ^ 2) * 0 - (2 * a * b) * t = x := by
        rw [hp, mul_zero, zero_sub, div_mul_cancel₀ _ ht.ne', neg_neg]
      have hr : (a ^ 2 + b ^ 2) * t - (2 * a * b) * 0 = r := by
        rw [hs, mul_zero, sub_zero, div_mul_cancel₀ _ ht.ne']
      rw [hx, hr] at h
      exact rankOneUnitaryConj_trans h (by simpa [r, hpz] using phase_conjugates hpu x (r : ℂ))

end Langlands.Shimura.KottwitzReal
