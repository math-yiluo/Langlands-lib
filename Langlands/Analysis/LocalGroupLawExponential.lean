import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Exponentials of continuous families of local commutative group laws -/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

set_option linter.unusedSectionVars false


namespace Langlands.Analysis.LocalGroupLaw

section Core

variable {P : Type*} [TopologicalSpace P] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The deviation `μ q a b - a - b` of a local law from addition. -/
def defect (μ : P → K → K → K) (q : P) (a b : K) : K := μ q a b - a - b

/-- Uniform data of a family of commutative local group laws `μ q` on the closed ball of radius
`r` in `K`, indexed by the parameters `q ∈ U`. The deviation from addition is Lipschitz with
constant `C * s` on the ball of radius `s ≤ r`, and `C * r ≤ 1 / 8`. -/
structure UniformLaw (μ : P → K → K → K) (U : Set P) (r C : ℝ) : Prop where
  r_pos : 0 < r
  C_nonneg : 0 ≤ C
  small : C * r ≤ 1 / 8
  continuousOn : ContinuousOn (fun z : P × K × K => μ z.1 z.2.1 z.2.2)
    (U ×ˢ (closedBall (0 : K) r ×ˢ closedBall (0 : K) r))
  mul_zero : ∀ q ∈ U, ∀ a : K, ‖a‖ ≤ r → μ q a 0 = a
  comm : ∀ q ∈ U, ∀ a b : K, ‖a‖ ≤ r → ‖b‖ ≤ r → μ q a b = μ q b a
  assoc : ∀ q ∈ U, ∀ a b c : K, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖c‖ ≤ r →
    μ q (μ q a b) c = μ q a (μ q b c)
  defect_lipschitz : ∀ q ∈ U, ∀ s ≤ r, ∀ a b a' b' : K, ‖a‖ ≤ s → ‖b‖ ≤ s → ‖a'‖ ≤ s →
    ‖b'‖ ≤ s → ‖defect μ q a b - defect μ q a' b'‖ ≤ C * s * (‖a - a'‖ + ‖b - b'‖)

/-- The doubling map `x ↦ μ q x x`. -/
def dbl (μ : P → K → K → K) (q : P) (x : K) : K := μ q x x

/-- The approximants `Q^n (2^{-n} v)` of the exponential, with `Q` the doubling map. -/
def approx (μ : P → K → K → K) (q : P) (n : ℕ) (v : K) : K :=
  (dbl μ q)^[n] (((2 : ℂ) ^ n)⁻¹ • v)

theorem norm_halve (n : ℕ) (v : K) : ‖((2 : ℂ) ^ n)⁻¹ • v‖ = ‖v‖ / 2 ^ n := by
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_two, div_eq_inv_mul]

theorem halve_succ (n : ℕ) (v : K) :
    ((2 : ℂ) ^ n)⁻¹ • v = ((2 : ℂ) ^ (n + 1))⁻¹ • v + ((2 : ℂ) ^ (n + 1))⁻¹ • v := by
  rw [← add_smul]
  congr 1
  rw [pow_succ]
  ring

theorem halve_add (n : ℕ) (v w : K) :
    ((2 : ℂ) ^ n)⁻¹ • (v + w) = ((2 : ℂ) ^ n)⁻¹ • v + ((2 : ℂ) ^ n)⁻¹ • w :=
  smul_add _ _ _

/-- The exponential of a local law: the limit of the approximants `Q^n (2^{-n} v)`. -/
def localExp (μ : P → K → K → K) (q : P) (v : K) : K :=
  limUnder atTop fun n => approx μ q n v

/-- The inverse of the exponential on the closed ball of radius `r / 16`. -/
def localLog (μ : P → K → K → K) (r : ℝ) (q : P) (y : K) : K :=
  Function.invFunOn (localExp μ q) (closedBall 0 (r / 16)) y

theorem approx_zero (μ : P → K → K → K) (q : P) (v : K) : approx μ q 0 v = v := by
  simp [approx]

namespace UniformLaw

variable {μ : P → K → K → K} {U : Set P} {r C : ℝ} (h : UniformLaw μ U r C)
include h

theorem mul_eq (q : P) (a b : K) : μ q a b = a + b + defect μ q a b := by
  simp [defect]

/-- A uniform law restricts to smaller parameter sets and radii. -/
theorem mono {U' : Set P} {r' : ℝ} (hU : U' ⊆ U) (hr' : 0 < r') (hrr : r' ≤ r) :
    UniformLaw μ U' r' C where
  r_pos := hr'
  C_nonneg := h.C_nonneg
  small := le_trans (mul_le_mul_of_nonneg_left hrr h.C_nonneg) h.small
  continuousOn := h.continuousOn.mono (prod_mono hU
    (prod_mono (closedBall_subset_closedBall hrr) (closedBall_subset_closedBall hrr)))
  mul_zero q hq a ha := h.mul_zero q (hU hq) a (ha.trans hrr)
  comm q hq a b ha hb := h.comm q (hU hq) a b (ha.trans hrr) (hb.trans hrr)
  assoc q hq a b c ha hb hc :=
    h.assoc q (hU hq) a b c (ha.trans hrr) (hb.trans hrr) (hc.trans hrr)
  defect_lipschitz q hq s hs := h.defect_lipschitz q (hU hq) s (hs.trans hrr)

theorem zero_mul {q : P} (hq : q ∈ U) {b : K} (hb : ‖b‖ ≤ r) : μ q 0 b = b := by
  rw [h.comm q hq 0 b (by simpa using h.r_pos.le) hb, h.mul_zero q hq b hb]

theorem defect_zero_right {q : P} (hq : q ∈ U) {a : K} (ha : ‖a‖ ≤ r) :
    defect μ q a 0 = 0 := by
  simp [defect, h.mul_zero q hq a ha]

theorem norm_defect_le {q : P} (hq : q ∈ U) {s : ℝ} (hs : s ≤ r) {a b : K} (ha : ‖a‖ ≤ s)
    (hb : ‖b‖ ≤ s) : ‖defect μ q a b‖ ≤ C * s * ‖b‖ := by
  have h0 : 0 ≤ s := (norm_nonneg _).trans ha
  have := h.defect_lipschitz q hq s hs a b a 0 ha hb ha (by simpa using h0)
  rwa [h.defect_zero_right hq (ha.trans hs), sub_zero, sub_self, norm_zero, zero_add,
    sub_zero] at this

theorem norm_mul_le {q : P} (hq : q ∈ U) {s : ℝ} (hs : s ≤ r) {a b : K} (ha : ‖a‖ ≤ s)
    (hb : ‖b‖ ≤ s) : ‖μ q a b‖ ≤ ‖a‖ + ‖b‖ + C * s * ‖b‖ := by
  rw [h.mul_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (h.norm_defect_le hq hs ha hb))

theorem dbl_zero {q : P} (hq : q ∈ U) : dbl μ q 0 = 0 :=
  h.mul_zero q hq 0 (by simpa using h.r_pos.le)

theorem iterate_dbl_zero {q : P} (hq : q ∈ U) (k : ℕ) : (dbl μ q)^[k] 0 = 0 :=
  Function.iterate_fixed (h.dbl_zero hq) k

theorem norm_dbl_sub_le {q : P} (hq : q ∈ U) {s : ℝ} (hs : s ≤ r) {x y : K} (hx : ‖x‖ ≤ s)
    (hy : ‖y‖ ≤ s) : ‖dbl μ q x - dbl μ q y‖ ≤ (2 + 2 * C * s) * ‖x - y‖ := by
  have hd := h.defect_lipschitz q hq s hs x x y y hx hx hy hy
  have he : dbl μ q x - dbl μ q y = (x - y) + (x - y) + (defect μ q x x - defect μ q y y) := by
    simp only [dbl, defect]; abel
  rw [he]
  calc _ ≤ ‖x - y‖ + ‖x - y‖ + ‖defect μ q x x - defect μ q y y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖x - y‖ + ‖x - y‖ + C * s * (‖x - y‖ + ‖x - y‖) := add_le_add le_rfl hd
    _ = _ := by ring

/-- Lipschitz bound for the iterates of the doubling map on a small ball. -/
theorem norm_iterate_dbl_sub_le {q : P} (hq : q ∈ U) {s : ℝ} {n : ℕ}
    (hs1 : C * 2 ^ n * s ≤ 1 / 8) (hs2 : 2 ^ (n + 1) * s ≤ r) :
    ∀ k ≤ n, ∀ x y : K, ‖x‖ ≤ s → ‖y‖ ≤ s →
      ‖(dbl μ q)^[k] x - (dbl μ q)^[k] y‖ ≤ 2 ^ k * (1 + 2 * C * 2 ^ k * s) * ‖x - y‖ := by
  intro k
  induction k with
  | zero =>
    intro _ x y hx _
    have h0 : 0 ≤ s := (norm_nonneg _).trans hx
    have : 0 ≤ 2 * C * 2 ^ 0 * s := by have := h.C_nonneg; positivity
    simp only [Function.iterate_zero, id, pow_zero, one_mul]
    nlinarith [norm_nonneg (x - y)]
  | succ k ih =>
    intro hk x y hx hy
    have h0 : 0 ≤ s := (norm_nonneg _).trans hx
    have hC := h.C_nonneg
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hpow : (2 : ℝ) ^ (k + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
    set t := C * 2 ^ k * s with ht_def
    have ht0 : 0 ≤ t := by positivity
    have ht : t ≤ 1 / 16 := by
      have : C * 2 ^ (k + 1) * s ≤ C * 2 ^ n * s := by gcongr
      rw [pow_succ] at this
      nlinarith
    set sk := 2 ^ k * (1 + 2 * t) * s with hsk_def
    have hbound : ∀ z : K, ‖z‖ ≤ s → ‖(dbl μ q)^[k] z‖ ≤ sk := by
      intro z hz
      have := ih hkn z 0 hz (by simpa using h0)
      rw [h.iterate_dbl_zero hq, sub_zero, sub_zero] at this
      refine this.trans ?_
      rw [hsk_def, ht_def]
      have : 0 ≤ 2 ^ k * (1 + 2 * C * 2 ^ k * s) := by positivity
      calc _ ≤ 2 ^ k * (1 + 2 * C * 2 ^ k * s) * s := mul_le_mul_of_nonneg_left hz this
        _ = _ := by ring
    have hskr : sk ≤ r := by
      have h2k : (2 : ℝ) ^ k * 2 ≤ 2 ^ (n + 1) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have : sk ≤ 2 ^ k * 2 * s := by
        have h2k0 : (0 : ℝ) ≤ 2 ^ k := by positivity
        rw [hsk_def]
        have : (1 + 2 * t) ≤ 2 := by linarith
        have := mul_le_mul_of_nonneg_left this h2k0
        nlinarith
      exact this.trans ((mul_le_mul_of_nonneg_right h2k h0).trans hs2)
    have hstep := h.norm_dbl_sub_le hq hskr (hbound x hx) (hbound y hy)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hstep.trans ?_
    have hih := ih hkn x y hx hy
    have hCsk : C * sk = t * (1 + 2 * t) := by rw [hsk_def, ht_def]; ring
    calc (2 + 2 * C * sk) * ‖(dbl μ q)^[k] x - (dbl μ q)^[k] y‖
        ≤ (2 + 2 * C * sk) * (2 ^ k * (1 + 2 * C * 2 ^ k * s) * ‖x - y‖) := by
          gcongr
      _ = 2 ^ (k + 1) * ((1 + t * (1 + 2 * t)) * (1 + 2 * t)) * ‖x - y‖ := by
          have e1 : 2 * C * 2 ^ k * s = 2 * t := by rw [ht_def]; ring
          rw [mul_assoc 2 C sk, hCsk, e1, pow_succ]; ring
      _ ≤ 2 ^ (k + 1) * (1 + 2 * C * 2 ^ (k + 1) * s) * ‖x - y‖ := by
          have e : 2 * C * 2 ^ (k + 1) * s = 4 * t := by rw [ht_def, pow_succ]; ring
          rw [e]
          gcongr
          nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht),
            mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht)]

/-- The simplified Lipschitz bound `5/4 * 2^k` for the iterates. -/
theorem norm_iterate_dbl_sub_le' {q : P} (hq : q ∈ U) {s : ℝ} {n : ℕ}
    (hs1 : C * 2 ^ n * s ≤ 1 / 8) (hs2 : 2 ^ (n + 1) * s ≤ r) {k : ℕ} (hk : k ≤ n) {x y : K}
    (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖(dbl μ q)^[k] x - (dbl μ q)^[k] y‖ ≤ 5 / 4 * 2 ^ k * ‖x - y‖ := by
  refine (h.norm_iterate_dbl_sub_le hq hs1 hs2 k hk x y hx hy).trans ?_
  have h0 : 0 ≤ s := (norm_nonneg _).trans hx
  have hC := h.C_nonneg
  have : C * 2 ^ k * s ≤ C * 2 ^ n * s := by
    gcongr
    · norm_num
  have : 2 ^ k * (1 + 2 * C * 2 ^ k * s) ≤ 5 / 4 * 2 ^ k := by nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem norm_iterate_dbl_le {q : P} (hq : q ∈ U) {s : ℝ} {n : ℕ}
    (hs1 : C * 2 ^ n * s ≤ 1 / 8) (hs2 : 2 ^ (n + 1) * s ≤ r) {k : ℕ} (hk : k ≤ n) {x : K}
    (hx : ‖x‖ ≤ s) : ‖(dbl μ q)^[k] x‖ ≤ 5 / 4 * 2 ^ k * ‖x‖ := by
  have h0 : 0 ≤ s := (norm_nonneg _).trans hx
  have := h.norm_iterate_dbl_sub_le' hq hs1 hs2 hk hx (y := 0) (by simpa using h0)
  rwa [h.iterate_dbl_zero hq, sub_zero, sub_zero] at this

/-- Scaled form of the hypotheses of `norm_iterate_dbl_sub_le`. -/
theorem scaled_hyp {t : ℝ} (ht : 0 ≤ t) (htr : 2 * t ≤ r) (n : ℕ) :
    C * 2 ^ n * (t / 2 ^ n) ≤ 1 / 8 ∧ 2 ^ (n + 1) * (t / 2 ^ n) ≤ r := by
  have hC := h.C_nonneg
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have e1 : C * 2 ^ n * (t / 2 ^ n) = C * t := by field_simp
  have e2 : 2 ^ (n + 1) * (t / 2 ^ n) = 2 * t := by rw [pow_succ]; field_simp
  refine ⟨?_, by rw [e2]; exact htr⟩
  rw [e1]
  have : C * t ≤ C * r := mul_le_mul_of_nonneg_left (by linarith) hC
  linarith [h.small]

/-- Lipschitz bound for the iterates of the doubling map on the ball of radius `t / 2 ^ n`. -/
theorem norm_iterate_dbl_sub_le_scaled {q : P} (hq : q ∈ U) {t : ℝ} (htr : 2 * t ≤ r)
    {n k : ℕ} (hk : k ≤ n) {x y : K} (hx : ‖x‖ ≤ t / 2 ^ n) (hy : ‖y‖ ≤ t / 2 ^ n) :
    ‖(dbl μ q)^[k] x - (dbl μ q)^[k] y‖ ≤ 5 / 4 * 2 ^ k * ‖x - y‖ := by
  have ht : 0 ≤ t := by
    have := (norm_nonneg x).trans hx
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h' => absurd h'.2 (not_le.2 h2n))
  obtain ⟨hs1, hs2⟩ := h.scaled_hyp ht htr n
  exact h.norm_iterate_dbl_sub_le' hq hs1 hs2 hk hx hy

theorem norm_iterate_dbl_le_scaled {q : P} (hq : q ∈ U) {t : ℝ} (htr : 2 * t ≤ r)
    {n k : ℕ} (hk : k ≤ n) {x : K} (hx : ‖x‖ ≤ t / 2 ^ n) :
    ‖(dbl μ q)^[k] x‖ ≤ 5 / 4 * 2 ^ k * ‖x‖ := by
  have h0 : 0 ≤ t / 2 ^ n := (norm_nonneg _).trans hx
  have := h.norm_iterate_dbl_sub_le_scaled hq htr hk hx (y := 0) (by simpa using h0)
  rwa [h.iterate_dbl_zero hq, sub_zero, sub_zero] at this

/-- The product of two elements of the ball of radius `r` is bounded by `9 / 8` times the sum
of their norms. -/
theorem norm_mul_le' {q : P} (hq : q ∈ U) {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖μ q a b‖ ≤ 9 / 8 * (‖a‖ + ‖b‖) := by
  have hs : max ‖a‖ ‖b‖ ≤ r := max_le ha hb
  have := h.norm_mul_le hq hs (le_max_left _ _) (le_max_right _ _)
  have hC := h.C_nonneg
  have h1 : C * max ‖a‖ ‖b‖ ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hs hC).trans h.small
  have h2 : C * max ‖a‖ ‖b‖ * ‖b‖ ≤ 1 / 8 * ‖b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The doubling map is a homomorphism for the local law on the ball of radius `r / 4`. -/
theorem dbl_mul {q : P} (hq : q ∈ U) {a b : K} (ha : ‖a‖ ≤ r / 4) (hb : ‖b‖ ≤ r / 4) :
    dbl μ q (μ q a b) = μ q (dbl μ q a) (dbl μ q b) := by
  have hr := h.r_pos
  have ha' : ‖a‖ ≤ r := by linarith
  have hb' : ‖b‖ ≤ r := by linarith
  have hab : ‖μ q a b‖ ≤ r := by have := h.norm_mul_le' hq ha' hb'; linarith
  have hbb : ‖μ q b b‖ ≤ r := by have := h.norm_mul_le' hq hb' hb'; linarith
  simp only [dbl]
  rw [h.assoc q hq a b (μ q a b) ha' hb' hab, ← h.assoc q hq b a b hb' ha' hb',
    h.comm q hq b a hb' ha', h.assoc q hq a b b ha' hb' hb',
    ← h.assoc q hq a a (μ q b b) ha' ha' hbb]

theorem iterate_dbl_mul {q : P} (hq : q ∈ U) {x y : K} (k : ℕ)
    (hxy : ∀ j < k, ‖(dbl μ q)^[j] x‖ ≤ r / 4 ∧ ‖(dbl μ q)^[j] y‖ ≤ r / 4) :
    (dbl μ q)^[k] (μ q x y) = μ q ((dbl μ q)^[k] x) ((dbl μ q)^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih (fun j hj => hxy j (by omega))]
    exact h.dbl_mul hq (hxy k (by omega)).1 (hxy k (by omega)).2

theorem norm_approx_le {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) (n : ℕ) :
    ‖approx μ q n v‖ ≤ 5 / 4 * ‖v‖ := by
  have hr := h.r_pos
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hx : ‖((2 : ℂ) ^ n)⁻¹ • v‖ ≤ r / 4 / 2 ^ n := by
    rw [norm_halve]; gcongr
  have := h.norm_iterate_dbl_le_scaled hq (by linarith) le_rfl hx
  rw [norm_halve] at this
  unfold approx
  calc _ ≤ 5 / 4 * 2 ^ n * (‖v‖ / 2 ^ n) := this
    _ = 5 / 4 * ‖v‖ := by field_simp

/-- Consecutive approximants differ by a geometrically decreasing amount. -/
theorem norm_approx_succ_sub_le {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) (n : ℕ) :
    ‖approx μ q (n + 1) v - approx μ q n v‖ ≤ C * ‖v‖ ^ 2 * (1 / 2) ^ n := by
  have hr := h.r_pos
  have hC := h.C_nonneg
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set x : K := ((2 : ℂ) ^ (n + 1))⁻¹ • v with hx_def
  have hxn : ‖x‖ = ‖v‖ / 2 ^ (n + 1) := norm_halve _ _
  have e1 : approx μ q (n + 1) v = (dbl μ q)^[n] (dbl μ q x) := by
    rw [approx, Function.iterate_succ_apply]
  have e2 : approx μ q n v = (dbl μ q)^[n] (x + x) := by
    rw [approx, halve_succ]
  rw [e1, e2]
  have hxs : ‖x‖ ≤ r / 2 / 2 ^ n / 4 := by
    rw [hxn, pow_succ]
    have : ‖v‖ / (2 ^ n * 2) ≤ r / 4 / (2 ^ n * 2) := by gcongr
    calc _ ≤ r / 4 / (2 ^ n * 2) := this
      _ = r / 2 / 2 ^ n / 4 := by field_simp
  have hs0 : 0 ≤ r / 2 / 2 ^ n := by positivity
  have hsr : r / 2 / 2 ^ n ≤ r := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc r / 2 / 2 ^ n ≤ r / 2 / 1 := by gcongr
      _ ≤ r := by linarith
  have hxr : ‖x‖ ≤ r := by linarith
  have hQx : ‖dbl μ q x‖ ≤ r / 2 / 2 ^ n := by
    have := h.norm_mul_le' hq hxr hxr
    unfold dbl; linarith
  have hxx : ‖x + x‖ ≤ r / 2 / 2 ^ n := (norm_add_le _ _).trans (by linarith)
  have hL := h.norm_iterate_dbl_sub_le_scaled hq (by linarith) le_rfl hQx hxx
  have hdef : dbl μ q x - (x + x) = defect μ q x x := by simp only [dbl, defect]; abel
  rw [hdef] at hL
  have hD := h.norm_defect_le hq hxr le_rfl le_rfl
  calc _ ≤ 5 / 4 * 2 ^ n * ‖defect μ q x x‖ := hL
    _ ≤ 5 / 4 * 2 ^ n * (C * ‖x‖ * ‖x‖) := by gcongr
    _ = 5 / 16 * (C * ‖v‖ ^ 2 * (1 / 2) ^ n) := by
        rw [hxn, one_div_pow, pow_succ]; field_simp; ring
    _ ≤ C * ‖v‖ ^ 2 * (1 / 2) ^ n := by
        have : 0 ≤ C * ‖v‖ ^ 2 * (1 / 2) ^ n := by positivity
        linarith

variable [CompleteSpace K]

theorem le_geometric {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) (n : ℕ) :
    dist (approx μ q n v) (approx μ q (n + 1) v) ≤ C * ‖v‖ ^ 2 * (1 / 2) ^ n := by
  rw [dist_comm, dist_eq_norm]
  exact h.norm_approx_succ_sub_le hq hv n

theorem tendsto_approx {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) :
    Tendsto (fun n => approx μ q n v) atTop (𝓝 (localExp μ q v)) :=
  (cauchySeq_of_le_geometric (1 / 2) (C * ‖v‖ ^ 2) (by norm_num)
    (h.le_geometric hq hv)).tendsto_limUnder

theorem norm_approx_sub_localExp_le {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) (n : ℕ) :
    ‖approx μ q n v - localExp μ q v‖ ≤ 2 * C * ‖v‖ ^ 2 * (1 / 2) ^ n := by
  have := dist_le_of_le_geometric_of_tendsto (1 / 2) (C * ‖v‖ ^ 2) (by norm_num)
    (h.le_geometric hq hv) (h.tendsto_approx hq hv) n
  rw [dist_eq_norm] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem norm_localExp_sub_le {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) :
    ‖localExp μ q v - v‖ ≤ 2 * C * ‖v‖ ^ 2 := by
  have := h.norm_approx_sub_localExp_le hq hv 0
  rwa [approx_zero, norm_sub_rev, pow_zero, mul_one] at this

theorem norm_localExp_le {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 4) :
    ‖localExp μ q v‖ ≤ 5 / 4 * ‖v‖ :=
  le_of_tendsto' ((continuous_norm.tendsto _).comp (h.tendsto_approx hq hv))
    fun n => h.norm_approx_le hq hv n

theorem localExp_zero {q : P} (hq : q ∈ U) : localExp μ q 0 = 0 := by
  have := h.norm_localExp_le hq (v := 0) (by rw [norm_zero]; linarith [h.r_pos])
  simpa using this

theorem continuousOn_iterate_dbl {t : ℝ} (htr : 2 * t ≤ r) (n : ℕ) :
    ∀ k ≤ n, ContinuousOn (fun z : P × K => (dbl μ z.1)^[k] z.2)
      (U ×ˢ closedBall (0 : K) (t / 2 ^ n)) := by
  intro k
  induction k with
  | zero => intro _; simpa using continuousOn_snd
  | succ k ih =>
    intro hk
    have hc := ih (by omega)
    have hbound : ∀ z ∈ U ×ˢ closedBall (0 : K) (t / 2 ^ n), ‖(dbl μ z.1)^[k] z.2‖ ≤ r := by
      rintro ⟨q, x⟩ ⟨hq, hx⟩
      rw [mem_closedBall_zero_iff] at hx
      have h1 := h.norm_iterate_dbl_le_scaled hq htr (k := k) (by omega) hx
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have ht : 0 ≤ t := by
        have := (norm_nonneg x).trans hx
        exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h' => absurd h'.2 (not_le.2 h2n))
      have hkn : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ 5 / 4 * 2 ^ k * ‖x‖ := h1
        _ ≤ 5 / 4 * 2 ^ n * (t / 2 ^ n) := by gcongr
        _ = 5 / 4 * t := by field_simp
        _ ≤ r := by linarith
    simp only [Function.iterate_succ_apply']
    refine h.continuousOn.comp (continuousOn_fst.prodMk (hc.prodMk hc)) ?_
    intro z hz
    exact ⟨hz.1, mem_closedBall_zero_iff.2 (hbound z hz), mem_closedBall_zero_iff.2 (hbound z hz)⟩

theorem continuousOn_approx (n : ℕ) :
    ContinuousOn (fun z : P × K => approx μ z.1 n z.2) (U ×ˢ closedBall (0 : K) (r / 4)) := by
  have hr := h.r_pos
  have hc := h.continuousOn_iterate_dbl (t := r / 4) (by linarith) n n le_rfl
  refine hc.comp (continuousOn_fst.prodMk (continuousOn_snd.const_smul _)) ?_
  rintro ⟨q, v⟩ ⟨hq, hv⟩
  rw [mem_closedBall_zero_iff] at hv
  have hv' : ‖v‖ ≤ r / 4 := hv
  refine ⟨hq, mem_closedBall_zero_iff.2 ?_⟩
  change ‖((2 : ℂ) ^ n)⁻¹ • v‖ ≤ r / 4 / 2 ^ n
  rw [norm_halve]
  gcongr

theorem tendstoUniformlyOn_approx :
    TendstoUniformlyOn (fun n (z : P × K) => approx μ z.1 n z.2)
      (fun z => localExp μ z.1 z.2) atTop (U ×ˢ closedBall (0 : K) (r / 4)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC := h.C_nonneg
  have ht : Tendsto (fun n : ℕ => 2 * C * (r / 4) ^ 2 * (1 / 2) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * C * (r / 4) ^ 2)
    rwa [MulZeroClass.mul_zero] at this
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  have hz2 : ‖z.2‖ ≤ r / 4 := mem_closedBall_zero_iff.1 hz.2
  refine lt_of_le_of_lt ((h.norm_approx_sub_localExp_le hz.1 hz2 n).trans ?_) hn
  have h2C : (0 : ℝ) ≤ 2 * C := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz2 2) h2C) (by positivity)

/-- The exponential is jointly continuous in the parameter and the vector. -/
theorem continuousOn_localExp :
    ContinuousOn (fun z : P × K => localExp μ z.1 z.2) (U ×ˢ closedBall (0 : K) (r / 4)) :=
  h.tendstoUniformlyOn_approx.continuousOn (Frequently.of_forall fun n => h.continuousOn_approx n)

/-- The exponential turns addition into the local law. -/
theorem localExp_add {q : P} (hq : q ∈ U) {v w : K} (hv : ‖v‖ ≤ r / 8) (hw : ‖w‖ ≤ r / 8) :
    localExp μ q (v + w) = μ q (localExp μ q v) (localExp μ q w) := by
  have hr := h.r_pos
  have hC := h.C_nonneg
  have hv' : ‖v‖ ≤ r / 4 := by linarith
  have hw' : ‖w‖ ≤ r / 4 := by linarith
  have hvw : ‖v + w‖ ≤ r / 4 := (norm_add_le _ _).trans (by linarith)
  have hbound : ∀ n : ℕ, ‖μ q (approx μ q n v) (approx μ q n w) - approx μ q n (v + w)‖ ≤
      5 / 4 * C * (r / 8) ^ 2 * (1 / 2) ^ n := by
    intro n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    set x : K := ((2 : ℂ) ^ n)⁻¹ • v
    set y : K := ((2 : ℂ) ^ n)⁻¹ • w
    have hx : ‖x‖ ≤ r / 8 / 2 ^ n := by rw [norm_halve]; gcongr
    have hy : ‖y‖ ≤ r / 8 / 2 ^ n := by rw [norm_halve]; gcongr
    have hσr : r / 8 / 2 ^ n ≤ r / 8 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hsmall : ∀ j ≤ n, ∀ z : K, ‖z‖ ≤ r / 8 / 2 ^ n → ‖(dbl μ q)^[j] z‖ ≤ r / 4 := by
      intro j hj z hz
      have h1 := h.norm_iterate_dbl_le_scaled hq (t := r / 8) (by linarith) hj hz
      have hjn : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
      calc _ ≤ 5 / 4 * 2 ^ j * ‖z‖ := h1
        _ ≤ 5 / 4 * 2 ^ n * (r / 8 / 2 ^ n) := by gcongr
        _ = 5 / 4 * (r / 8) := by field_simp
        _ ≤ r / 4 := by linarith
    have hmul : μ q (approx μ q n v) (approx μ q n w) = (dbl μ q)^[n] (μ q x y) :=
      (h.iterate_dbl_mul hq n fun j hj =>
        ⟨hsmall j hj.le x hx, hsmall j hj.le y hy⟩).symm
    have hadd : approx μ q n (v + w) = (dbl μ q)^[n] (x + y) := by
      rw [approx, halve_add]
    rw [hmul, hadd]
    have hxr : ‖x‖ ≤ r := by linarith
    have hyr : ‖y‖ ≤ r := by linarith
    have hs : r / 2 / 2 ^ n = 4 * (r / 8 / 2 ^ n) := by field_simp; ring
    have hxy1 : ‖μ q x y‖ ≤ r / 2 / 2 ^ n := by
      have := h.norm_mul_le' hq hxr hyr
      rw [hs]; nlinarith [norm_nonneg x, norm_nonneg y]
    have hxy2 : ‖x + y‖ ≤ r / 2 / 2 ^ n := by
      rw [hs]; have := norm_add_le x y; nlinarith [norm_nonneg x, norm_nonneg y]
    have hL := h.norm_iterate_dbl_sub_le_scaled hq (t := r / 2) (by linarith) le_rfl hxy1 hxy2
    have hdef : μ q x y - (x + y) = defect μ q x y := by simp only [defect]; abel
    rw [hdef] at hL
    have hD := h.norm_defect_le hq (by linarith : r / 8 / 2 ^ n ≤ r) hx hy
    have hD' : ‖defect μ q x y‖ ≤ C * (r / 8 / 2 ^ n) * (r / 8 / 2 ^ n) :=
      hD.trans (mul_le_mul_of_nonneg_left hy (by positivity))
    calc _ ≤ 5 / 4 * 2 ^ n * ‖defect μ q x y‖ := hL
      _ ≤ 5 / 4 * 2 ^ n * (C * (r / 8 / 2 ^ n) * (r / 8 / 2 ^ n)) := by gcongr
      _ = 5 / 4 * C * (r / 8) ^ 2 * (1 / 2) ^ n := by
          rw [one_div_pow]; field_simp
  have hE := h.tendsto_approx hq hvw
  have hD : Tendsto (fun n => μ q (approx μ q n v) (approx μ q n w) - approx μ q n (v + w))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (5 / 4 * C * (r / 8) ^ 2)
    rwa [MulZeroClass.mul_zero] at this
  have h1 : Tendsto (fun n => μ q (approx μ q n v) (approx μ q n w)) atTop
      (𝓝 (localExp μ q (v + w))) := by
    have := hE.add hD
    rw [add_zero] at this
    exact this.congr fun n => by abel
  have hEv := h.norm_localExp_le hq hv'
  have hEw := h.norm_localExp_le hq hw'
  have h2 : Tendsto (fun n => μ q (approx μ q n v) (approx μ q n w)) atTop
      (𝓝 (μ q (localExp μ q v) (localExp μ q w))) := by
    have hc := h.continuousOn (q, localExp μ q v, localExp μ q w)
      ⟨hq, mem_closedBall_zero_iff.2 (by linarith), mem_closedBall_zero_iff.2 (by linarith)⟩
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
      ((h.tendsto_approx hq hv').prodMk_nhds (h.tendsto_approx hq hw')),
      Eventually.of_forall fun n => ⟨hq, ?_, ?_⟩⟩)
    · have := h.norm_approx_le hq hv' n
      exact mem_closedBall_zero_iff.2 (by linarith)
    · have := h.norm_approx_le hq hw' n
      exact mem_closedBall_zero_iff.2 (by linarith)
  exact tendsto_nhds_unique h1 h2

/-- On the ball of radius `r / 16` the exponential is close to the identity. -/
theorem norm_localExp_sub_localExp_sub_le {q : P} (hq : q ∈ U) {v w : K} (hv : ‖v‖ ≤ r / 16)
    (hw : ‖w‖ ≤ r / 16) :
    ‖localExp μ q v - localExp μ q w - (v - w)‖ ≤ 1 / 16 * ‖v - w‖ := by
  have hr := h.r_pos
  have hC := h.C_nonneg
  set u := v - w with hu
  have hu8 : ‖u‖ ≤ r / 8 := (norm_sub_le _ _).trans (by linarith)
  have hvwu : v = w + u := by rw [hu]; abel
  have hadd := h.localExp_add hq (v := w) (w := u) (by linarith) hu8
  rw [← hvwu] at hadd
  set a := localExp μ q w
  set b := localExp μ q u
  have ha : ‖a‖ ≤ 5 / 4 * ‖w‖ := h.norm_localExp_le hq (by linarith)
  have hb : ‖b‖ ≤ 5 / 4 * ‖u‖ := h.norm_localExp_le hq (by linarith)
  have hs : 5 * r / 32 ≤ r := by linarith
  have ha' : ‖a‖ ≤ 5 * r / 32 := by linarith
  have hb' : ‖b‖ ≤ 5 * r / 32 := by linarith
  have hD := h.norm_defect_le hq hs ha' hb'
  have hbu := h.norm_localExp_sub_le hq (v := u) (by linarith)
  have he : localExp μ q v - a - u = (b - u) + defect μ q a b := by
    rw [hadd]; simp only [defect]; abel
  rw [he]
  have h1 : C * (5 * r / 32) * ‖b‖ ≤ C * (5 * r / 32) * (5 / 4 * ‖u‖) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : 2 * C * ‖u‖ ^ 2 ≤ 2 * C * (r / 8) * ‖u‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu8 (by positivity))
      (norm_nonneg _)
  have h3 : C * r * ‖u‖ ≤ 1 / 8 * ‖u‖ := mul_le_mul_of_nonneg_right h.small (norm_nonneg _)
  calc ‖b - u + defect μ q a b‖ ≤ ‖b - u‖ + ‖defect μ q a b‖ := norm_add_le _ _
    _ ≤ 1 / 16 * ‖u‖ := by nlinarith [norm_nonneg u]

/-- Uniform injectivity of the exponential on the ball of radius `r / 16`. -/
theorem norm_sub_le_norm_localExp_sub {q : P} (hq : q ∈ U) {v w : K} (hv : ‖v‖ ≤ r / 16)
    (hw : ‖w‖ ≤ r / 16) :
    ‖v - w‖ ≤ 16 / 15 * ‖localExp μ q v - localExp μ q w‖ := by
  have h1 := h.norm_localExp_sub_localExp_sub_le hq hv hw
  have h4 := norm_sub_norm_le (v - w) (localExp μ q v - localExp μ q w)
  rw [norm_sub_rev (v - w)] at h4
  linarith

theorem injOn_localExp {q : P} (hq : q ∈ U) :
    InjOn (localExp μ q) (closedBall (0 : K) (r / 16)) := by
  intro v hv w hw hvw
  rw [mem_closedBall_zero_iff] at hv hw
  have := h.norm_sub_le_norm_localExp_sub hq hv hw
  rw [hvw, sub_self, norm_zero, MulZeroClass.mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The image under the exponential of the closed ball of radius `r / 16` contains the closed
ball of radius `15 r / 256`. -/
theorem surjOn_localExp {q : P} (hq : q ∈ U) :
    SurjOn (localExp μ q) (closedBall (0 : K) (r / 16)) (closedBall 0 (15 * r / 256)) := by
  have hr := h.r_pos
  have happrox : ApproximatesLinearOn (localExp μ q) (ContinuousLinearMap.id ℂ K)
      (closedBall 0 (r / 16)) (1 / 16 : ℝ≥0) := by
    intro v hv w hw
    rw [mem_closedBall_zero_iff] at hv hw
    simpa using h.norm_localExp_sub_localExp_sub_le hq hv hw
  let f'symm : (ContinuousLinearMap.id ℂ K).NonlinearRightInverse :=
    { toFun := id
      nnnorm := 1
      bound' := fun y => by simp
      right_inv' := fun y => rfl }
  have := happrox.surjOn_closedBall_of_nonlinearRightInverse f'symm (b := 0)
    (ε := r / 16) (by positivity) le_rfl
  rw [h.localExp_zero hq] at this
  have e : (((f'symm.nnnorm : ℝ)⁻¹ - ((1 / 16 : ℝ≥0) : ℝ)) * (r / 16)) = 15 * r / 256 := by
    simp [f'symm]; ring
  rwa [e] at this

theorem localLog_mem {q : P} (hq : q ∈ U) {y : K} (hy : ‖y‖ ≤ 15 * r / 256) :
    ‖localLog μ r q y‖ ≤ r / 16 ∧ localExp μ q (localLog μ r q y) = y := by
  have := Function.invFunOn_pos (h.surjOn_localExp hq (mem_closedBall_zero_iff.2 hy))
  exact ⟨mem_closedBall_zero_iff.1 this.1, this.2⟩

theorem localLog_localExp {q : P} (hq : q ∈ U) {v : K} (hv : ‖v‖ ≤ r / 16) :
    localLog μ r q (localExp μ q v) = v :=
  (h.injOn_localExp hq).leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hv)

/-- The inverse of the exponential is jointly continuous. -/
theorem continuousOn_localLog :
    ContinuousOn (fun z : P × K => localLog μ r z.1 z.2)
      (U ×ˢ closedBall (0 : K) (15 * r / 256)) := by
  have hr := h.r_pos
  intro z hz
  obtain ⟨hq0, hy0⟩ := hz
  obtain ⟨q0, y0⟩ := z
  change q0 ∈ U at hq0
  change y0 ∈ closedBall (0 : K) (15 * r / 256) at hy0
  rw [mem_closedBall_zero_iff] at hy0
  obtain ⟨hv0, hEv0⟩ := h.localLog_mem hq0 hy0
  have hv0' : ‖localLog μ r q0 y0‖ ≤ r / 4 := by linarith
  change Tendsto (fun z : P × K => localLog μ r z.1 z.2)
    (𝓝[U ×ˢ closedBall (0 : K) (15 * r / 256)] (q0, y0)) (𝓝 (localLog μ r q0 y0))
  generalize localLog μ r q0 y0 = v0 at hv0 hEv0 hv0' ⊢
  have ht : Tendsto (fun z : P × K => (z.1, v0))
      (𝓝[U ×ˢ closedBall (0 : K) (15 * r / 256)] (q0, y0))
      (𝓝[U ×ˢ closedBall (0 : K) (r / 4)] (q0, v0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ⟨hz.1, mem_closedBall_zero_iff.2 hv0'⟩
  have hc : ContinuousWithinAt (fun z : P × K => localExp μ z.1 z.2)
      (U ×ˢ closedBall (0 : K) (r / 4)) (q0, v0) :=
    h.continuousOn_localExp _ (Set.mk_mem_prod hq0 (mem_closedBall_zero_iff.2 hv0'))
  have hcont : Tendsto ((fun z : P × K => localExp μ z.1 z.2) ∘ fun z : P × K => (z.1, v0))
      (𝓝[U ×ˢ closedBall (0 : K) (15 * r / 256)] (q0, y0))
      (𝓝 ((fun z : P × K => localExp μ z.1 z.2) (q0, v0))) :=
    hc.tendsto.comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z : P × K => ‖z.2 - y0‖)
      (𝓝[U ×ˢ closedBall (0 : K) (15 * r / 256)] (q0, y0)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_snd.tendsto (q0, y0)).mono_left
      nhdsWithin_le_nhds)
  have h2 : Tendsto (fun z : P × K => ‖localExp μ q0 v0 - localExp μ z.1 v0‖)
      (𝓝[U ×ˢ closedBall (0 : K) (15 * r / 256)] (q0, y0)) (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.1 hcont
    simpa only [Function.comp_apply, norm_sub_rev] using this
  have hlim := (h1.add h2).const_mul (16 / 15)
  rw [add_zero, MulZeroClass.mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [mem_closedBall_zero_iff] at hz2
  obtain ⟨hv, hEv⟩ := h.localLog_mem hz1 hz2
  have := h.norm_sub_le_norm_localExp_sub hz1 hv hv0
  rw [hEv] at this
  refine this.trans ?_
  have e : z.2 - localExp μ z.1 v0 = (z.2 - y0) + (localExp μ q0 v0 - localExp μ z.1 v0) := by
    rw [hEv0]; abel
  rw [e]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

theorem hasFDerivAt_localExp_zero {q : P} (hq : q ∈ U) :
    HasFDerivAt (localExp μ q) (ContinuousLinearMap.id ℂ K) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hr := h.r_pos
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun v : K => ‖v‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : K) (by positivity : 0 < r / 4)] with v hv
  rw [mem_closedBall_zero_iff] at hv
  rw [zero_add, h.localExp_zero hq, sub_zero, ContinuousLinearMap.id_apply, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact h.norm_localExp_sub_le hq hv

theorem localLog_zero {q : P} (hq : q ∈ U) : localLog μ r q 0 = 0 := by
  have hr := h.r_pos
  have := h.localLog_localExp hq (v := 0) (by rw [norm_zero]; positivity)
  rwa [h.localExp_zero hq] at this

theorem continuousAt_localLog_zero {q : P} (hq : q ∈ U) : ContinuousAt (localLog μ r q) 0 := by
  have hr := h.r_pos
  have hc : ContinuousWithinAt (fun z : P × K => localLog μ r z.1 z.2)
      (U ×ˢ closedBall (0 : K) (15 * r / 256)) (q, 0) :=
    h.continuousOn_localLog _ (Set.mk_mem_prod hq (mem_closedBall_self (by positivity)))
  have hc' : ContinuousWithinAt ((fun z : P × K => localLog μ r z.1 z.2) ∘ fun y : K => (q, y))
      (closedBall (0 : K) (15 * r / 256)) 0 :=
    hc.comp (continuous_const.prodMk continuous_id).continuousWithinAt
      fun y hy => Set.mk_mem_prod hq hy
  exact hc'.continuousAt (closedBall_mem_nhds _ (by positivity))

theorem differentiableAt_localLog_zero {q : P} (hq : q ∈ U) :
    DifferentiableAt ℂ (localLog μ r q) 0 := by
  have hr := h.r_pos
  have hf : HasFDerivAt (localExp μ q) ((ContinuousLinearEquiv.refl ℂ K : K ≃L[ℂ] K) : K →L[ℂ] K)
      (localLog μ r q 0) := by
    rw [ContinuousLinearEquiv.coe_refl, h.localLog_zero hq]
    exact h.hasFDerivAt_localExp_zero hq
  have hfg : ∀ᶠ y in 𝓝 (0 : K), localExp μ q (localLog μ r q y) = y := by
    filter_upwards [closedBall_mem_nhds (0 : K) (by positivity : 0 < 15 * r / 256)] with y hy
    exact (h.localLog_mem hq (mem_closedBall_zero_iff.1 hy)).2
  exact (HasFDerivAt.of_local_left_inverse (h.continuousAt_localLog_zero hq) hf hfg).differentiableAt

end UniformLaw

end Core

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- A family of commutative local group laws near `q₀`: jointly `C²` at `(q₀, 0, 0)`, with `0`
as identity, commutative and associative near `(q₀, 0, 0)`. -/
structure IsLocalCommGroupLaw (μ : P → K → K → K) (q₀ : P) : Prop where
  contDiffAt : ContDiffAt ℂ 2 (fun z : P × K × K => μ z.1 z.2.1 z.2.2) (q₀, 0, 0)
  mul_zero : ∀ᶠ z : P × K in 𝓝 (q₀, 0), μ z.1 z.2 0 = z.2
  comm : ∀ᶠ z : P × K × K in 𝓝 (q₀, 0, 0), μ z.1 z.2.1 z.2.2 = μ z.1 z.2.2 z.2.1
  assoc : ∀ᶠ z : P × K × K × K in 𝓝 (q₀, 0, 0, 0),
    μ z.1 (μ z.1 z.2.1 z.2.2.1) z.2.2.2 = μ z.1 z.2.1 (μ z.1 z.2.2.1 z.2.2.2)

theorem dist_triple_lt {q q₀ : P} {a b : K} {ε : ℝ} (hq : dist q q₀ < ε) (ha : ‖a‖ < ε)
    (hb : ‖b‖ < ε) : dist (q, a, b) (q₀, (0 : K), (0 : K)) < ε := by
  simp only [Prod.dist_eq, dist_zero_right]
  exact max_lt hq (max_lt ha hb)

/-- Uniform bounds for a `C²` family of commutative local group laws. -/
theorem IsLocalCommGroupLaw.exists_uniformLaw {μ : P → K → K → K} {q₀ : P}
    (hμ : IsLocalCommGroupLaw μ q₀) : ∃ ε > 0, ∃ r C : ℝ, UniformLaw μ (ball q₀ ε) r C := by
  set f : P × K × K → K := fun z => μ z.1 z.2.1 z.2.2 with hf_def
  have hc2 : ContDiffAt ℂ 2 f (q₀, 0, 0) := hμ.contDiffAt
  have hf1 : ContDiffAt ℂ 1 (fderiv ℂ f) (q₀, 0, 0) :=
    ContDiffAt.fderiv_right (m := 1) hc2 (by norm_num)
  obtain ⟨L, t, ht, hL⟩ := hf1.exists_lipschitzOnWith
  have hdiff : ∀ᶠ z in 𝓝 ((q₀, 0, 0) : P × K × K), DifferentiableAt ℂ f z :=
    (hc2.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (hdiff.and ht)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 hμ.mul_zero
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.eventually_nhds_iff.1 hμ.comm
  obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.eventually_nhds_iff.1 hμ.assoc
  set ε := min (min δ₁ δ₂) (min δ₃ δ₄) with hε_def
  have hε : 0 < ε := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have hε₁ : ε ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₄ : ε ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  -- the local identities
  have hmul0 : ∀ q a, dist q q₀ < ε → ‖a‖ < ε → μ q a 0 = a := by
    intro q a hq ha
    refine h₂ (y := (q, a)) ?_
    simp only [Prod.dist_eq, dist_zero_right]
    exact max_lt (hq.trans_le hε₂) (ha.trans_le hε₂)
  have hcomm : ∀ q a b, dist q q₀ < ε → ‖a‖ < ε → ‖b‖ < ε → μ q a b = μ q b a := by
    intro q a b hq ha hb
    exact h₃ ((dist_triple_lt hq ha hb).trans_le hε₃)
  have hzero_mul : ∀ q b, dist q q₀ < ε → ‖b‖ < ε → μ q 0 b = b := by
    intro q b hq hb
    rw [hcomm q 0 b hq (by simpa using hε) hb, hmul0 q b hq hb]
  have hdiffAt : ∀ q (c : K × K), dist q q₀ < ε → ‖c‖ < ε → DifferentiableAt ℂ f (q, c) := by
    intro q c hq hc
    refine (h₁ ?_).1
    show max (dist q q₀) (dist c 0) < δ₁
    rw [dist_zero_right]
    exact max_lt (hq.trans_le hε₁) (hc.trans_le hε₁)
  have hmemt : ∀ q (c : K × K), dist q q₀ < ε → ‖c‖ < ε → ((q, c) : P × K × K) ∈ t := by
    intro q c hq hc
    refine (h₁ ?_).2
    show max (dist q q₀) (dist c 0) < δ₁
    rw [dist_zero_right]
    exact max_lt (hq.trans_le hε₁) (hc.trans_le hε₁)
  -- the partial derivative at the origin is addition
  have hpartial : ∀ q, dist q q₀ < ε →
      (fderiv ℂ f (q, 0, 0)).comp (ContinuousLinearMap.inr ℂ P (K × K)) =
        ContinuousLinearMap.fst ℂ K K + ContinuousLinearMap.snd ℂ K K := by
    intro q hq
    have hd := (hdiffAt q 0 hq (by simpa using hε)).hasFDerivAt
    have hl : HasFDerivAt (fun a : K => μ q a 0)
        (((fderiv ℂ f (q, 0, 0)).comp (ContinuousLinearMap.inr ℂ P (K × K))).comp
          (ContinuousLinearMap.inl ℂ K K)) 0 := by
      have hin : HasFDerivAt (fun a : K => (a, (0 : K))) (ContinuousLinearMap.inl ℂ K K) 0 :=
        hasFDerivAt_prodMk_left 0 0
      have := hd.comp (0 : K) ((hasFDerivAt_prodMk_right q ((0 : K), (0 : K))).comp (0 : K) hin)
      exact this
    have hl' : HasFDerivAt (fun a : K => μ q a 0) (ContinuousLinearMap.id ℂ K) 0 := by
      refine (hasFDerivAt_id (0 : K)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : K) hε] with a ha
      rw [mem_ball_zero_iff] at ha
      exact hmul0 q a hq ha
    have hr : HasFDerivAt (fun b : K => μ q 0 b)
        (((fderiv ℂ f (q, 0, 0)).comp (ContinuousLinearMap.inr ℂ P (K × K))).comp
          (ContinuousLinearMap.inr ℂ K K)) 0 := by
      have hin : HasFDerivAt (fun b : K => ((0 : K), b)) (ContinuousLinearMap.inr ℂ K K) 0 :=
        hasFDerivAt_prodMk_right 0 0
      have := hd.comp (0 : K) ((hasFDerivAt_prodMk_right q ((0 : K), (0 : K))).comp (0 : K) hin)
      exact this
    have hr' : HasFDerivAt (fun b : K => μ q 0 b) (ContinuousLinearMap.id ℂ K) 0 := by
      refine (hasFDerivAt_id (0 : K)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : K) hε] with b hb
      rw [mem_ball_zero_iff] at hb
      exact hzero_mul q b hq hb
    have e1 := hl.unique hl'
    have e2 := hr.unique hr'
    refine ContinuousLinearMap.prod_ext ?_ ?_
    · rw [e1]; ext x; simp
    · rw [e2]; ext x; simp
  -- the derivative of the defect
  set D : P × K × K → K × K →L[ℂ] K := fun z =>
    (fderiv ℂ f z).comp (ContinuousLinearMap.inr ℂ P (K × K)) -
      (ContinuousLinearMap.fst ℂ K K + ContinuousLinearMap.snd ℂ K K) with hD_def
  have hDbound : ∀ q (c : K × K), dist q q₀ < ε → ‖c‖ < ε → ‖D (q, c)‖ ≤ L * ‖c‖ := by
    intro q c hq hc
    have e : D (q, c) = (fderiv ℂ f (q, c) - fderiv ℂ f (q, 0, 0)).comp
        (ContinuousLinearMap.inr ℂ P (K × K)) := by
      rw [hD_def]
      simp only
      rw [ContinuousLinearMap.sub_comp, hpartial q hq]
    rw [e]
    have hLip := hL.dist_le_mul (q, c) (hmemt q c hq hc) (q, 0, 0)
      (hmemt q 0 hq (by simpa using hε))
    rw [dist_eq_norm] at hLip
    have hd : dist ((q, c) : P × K × K) (q, 0, 0) = ‖c‖ := by
      show max (dist q q) (dist c 0) = ‖c‖
      rw [dist_self, dist_zero_right]
      exact max_eq_right (norm_nonneg _)
    rw [hd] at hLip
    calc _ ≤ ‖fderiv ℂ f (q, c) - fderiv ℂ f (q, 0, 0)‖ *
          ‖ContinuousLinearMap.inr ℂ P (K × K)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℂ f (q, c) - fderiv ℂ f (q, 0, 0)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℂ P (K × K)) (norm_nonneg _)
      _ ≤ L * ‖c‖ := by rw [mul_one]; exact hLip
  set r : ℝ := min (ε / 2) (1 / (8 * ((L : ℝ) + 1))) with hr_def
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ε, hε, r, L, ?_⟩
  refine
    { r_pos := hr0
      C_nonneg := hL0
      small := ?_
      continuousOn := ?_
      mul_zero := ?_
      comm := ?_
      assoc := ?_
      defect_lipschitz := ?_ }
  · have h1 : r ≤ 1 / (8 * ((L : ℝ) + 1)) := min_le_right _ _
    calc (L : ℝ) * r ≤ L * (1 / (8 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left h1 hL0
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  · intro z hz
    obtain ⟨hq, ha, hb⟩ := hz
    rw [mem_ball] at hq
    rw [mem_closedBall_zero_iff] at ha hb
    have hc : ‖z.2‖ < ε := by
      rw [Prod.norm_def]
      exact max_lt (ha.trans_lt hrε) (hb.trans_lt hrε)
    exact (hdiffAt z.1 z.2 hq hc).continuousAt.continuousWithinAt
  · intro q hq a ha
    exact hmul0 q a (mem_ball.1 hq) (ha.trans_lt hrε)
  · intro q hq a b ha hb
    exact hcomm q a b (mem_ball.1 hq) (ha.trans_lt hrε) (hb.trans_lt hrε)
  · intro q hq a b c ha hb hc
    refine h₄ (y := (q, a, b, c)) ?_
    simp only [Prod.dist_eq, dist_zero_right]
    exact (max_lt (mem_ball.1 hq) (max_lt (ha.trans_lt hrε) (max_lt (hb.trans_lt hrε)
      (hc.trans_lt hrε)))).trans_le hε₄
  · intro q hq s hs a b a' b' ha hb ha' hb'
    have hq' := mem_ball.1 hq
    set g : K × K → K := fun c => f (q, c) - (c.1 + c.2) with hg_def
    have hgd : ∀ c ∈ closedBall (0 : K × K) s, HasFDerivWithinAt g (D (q, c))
        (closedBall (0 : K × K) s) c := by
      intro c hc
      rw [mem_closedBall_zero_iff] at hc
      have hd := (hdiffAt q c hq' (hc.trans_lt (hs.trans_lt hrε))).hasFDerivAt
      have h1 : HasFDerivAt (fun c : K × K => f (q, c))
          ((fderiv ℂ f (q, c)).comp (ContinuousLinearMap.inr ℂ P (K × K))) c := by
        have := hd.comp c (hasFDerivAt_prodMk_right q c)
        exact this
      have h2 : HasFDerivAt (fun c : K × K => c.1 + c.2)
          (ContinuousLinearMap.fst ℂ K K + ContinuousLinearMap.snd ℂ K K) c :=
        hasFDerivAt_fst.add hasFDerivAt_snd
      exact (h1.sub h2).hasFDerivWithinAt
    have hbound : ∀ c ∈ closedBall (0 : K × K) s, ‖D (q, c)‖ ≤ L * s := by
      intro c hc
      rw [mem_closedBall_zero_iff] at hc
      exact (hDbound q c hq' (hc.trans_lt (hs.trans_lt hrε))).trans
        (mul_le_mul_of_nonneg_left hc hL0)
    have hab : ((a, b) : K × K) ∈ closedBall (0 : K × K) s := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha hb
    have hab' : ((a', b') : K × K) ∈ closedBall (0 : K × K) s := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le ha' hb'
    have hmvt := (convex_closedBall (0 : K × K) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hgd hbound hab' hab
    have e1 : defect μ q a b = g (a, b) := by simp [defect, hg_def, hf_def, sub_sub]
    have e2 : defect μ q a' b' = g (a', b') := by simp [defect, hg_def, hf_def, sub_sub]
    rw [e1, e2]
    refine hmvt.trans ?_
    have hn : ‖((a, b) : K × K) - (a', b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have hs0 : 0 ≤ (L : ℝ) * s := mul_nonneg hL0 ((norm_nonneg a).trans ha)
    exact mul_le_mul_of_nonneg_left hn hs0

end Smooth


end Langlands.Analysis.LocalGroupLaw
