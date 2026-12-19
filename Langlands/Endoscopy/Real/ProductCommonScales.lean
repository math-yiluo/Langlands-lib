import Langlands.Endoscopy.Real.ProductCentralTests
import Langlands.Endoscopy.Real.ProductRealModel
import Mathlib.Order.Filter.Finite

/-! # Reduction of a common scale to one residue class -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Filter

universe k l w a b

variable {s : Shape} {D : RealData.{w} s} {P : Problem D} {n : ℕ}

/-- The purely real occurrence and central character requirement at scale `n`. -/
def Problem.Occurs (P : Problem D) (n : ℕ) : Prop :=
  ∃ x, Discrete D x (P.scaled n) ∧ D.centre x = P.auxiliaryCharacter

theorem Problem.Occurs.odd (h : P.Occurs n) : Odd n := by
  obtain ⟨i, hi⟩ := s.hasS
  obtain ⟨_, hx, _⟩ := h
  have hw := hx.weights i
  rw [hi] at hw
  exact (Nat.odd_mul.mp hw).1

/-- An integral strict gap becomes larger than `2 * bound` at this scale. -/
theorem Problem.scaled_separated (h : 2 * P.bound < n) : Separated s P.bound (P.scaled n) := by
  have hg {a b : ℕ} (hab : a < b) : 2 * P.bound + n * a < n * b := by
    have hn := Nat.mul_le_mul_left n (show a + 1 ≤ b from hab)
    rw [mul_add, mul_one] at hn
    omega
  constructor
  · intro i hi
    have hw := P.regular.1 i hi
    simp only [mul_zero] at hw
    simpa only [Problem.scaled, mul_zero, add_zero] using hg hw
  · intro i j hij hi hj
    have hw := P.regular.2 i j hij hi hj
    simp only [mul_zero, zero_add] at hw
    exact hw.imp hg hg

variable {K : Type k} [Field K] [NumberField K] {L : Type l} [Field L] [NumberField L]
  {u : InfinitePlace K} {t : InfinitePlace L} {T : CentralTests s K} {U : CentralTests s L}

/-- A positive even period for the two finite families of central tests. -/
def jointPeriod (T : CentralTests s K) (U : CentralTests s L) : ℕ :=
  2 * (T.modulus * U.modulus)

theorem jointPeriod_pos (T : CentralTests s K) (U : CentralTests s L) : 0 < jointPeriod T U :=
  Nat.mul_pos (by decide) (Nat.mul_pos T.modulus_pos U.modulus_pos)

private theorem reduce_mod {M : ℕ} (hd : T.modulus ∣ M) :
    Balanced P u T (n % (2 * M)) ↔ Balanced P u T n := by
  have he := balanced_period (P := P) (u₀ := u) (n := n % (2 * M))
    (dvd_mul_of_dvd_left hd (n / (2 * M)))
  rwa [← mul_assoc, Nat.mod_add_div, iff_comm] at he

/-- An unbounded supply of admissible scales is equivalent to a single balanced
    residue with arbitrarily large real occurrences. -/
theorem commonScales_iff : CommonScales P u T t U ↔
    ∃ r : Fin (jointPeriod T U), Balanced P u T r ∧ Balanced P t U r ∧
      ∀ B : ℕ, ∃ n ≥ B, n % jointPeriod T U = r.val ∧ P.Occurs n := by
  have ht (n : ℕ) : Balanced P u T (n % jointPeriod T U) ↔ Balanced P u T n :=
    reduce_mod (dvd_mul_right _ _)
  have hu (n : ℕ) : Balanced P t U (n % jointPeriod T U) ↔ Balanced P t U n :=
    reduce_mod (dvd_mul_left _ _)
  constructor
  · intro h
    have hm : ∃ᶠ n : ℕ in atTop, ∃ r : Fin (jointPeriod T U),
        n % jointPeriod T U = r.val ∧ Admissible P u T n ∧ Admissible P t U n := by
      apply frequently_atTop.mpr
      intro B
      obtain ⟨n, hn, ha, hb⟩ := h B
      exact ⟨n, hn, ⟨_, Nat.mod_lt n (jointPeriod_pos T U)⟩, rfl, ha, hb⟩
    obtain ⟨r, hr⟩ := frequently_exists.mp hm
    obtain ⟨n, he, ha, hb⟩ := hr.exists
    refine ⟨r, he ▸ (ht n).mpr ha.2.2.1, he ▸ (hu n).mpr hb.2.2.1, ?_⟩
    exact frequently_atTop.mp (hr.mono fun n h => ⟨h.1, h.2.1.2.2.2⟩)
  · rintro ⟨r, ha, hb, hr⟩ B
    obtain ⟨n, hn, he, hx⟩ := hr (max B (2 * P.bound + 1))
    have hgt : 2 * P.bound < n := (le_max_right _ _).trans hn
    have hs := Problem.scaled_separated hgt
    have hp : 0 < n := by omega
    rw [← he] at ha hb
    exact ⟨n, (le_max_left _ _).trans hn, ⟨hp, hs, (ht n).mp ha, hx⟩,
      hp, hs, (hu n).mp hb, hx⟩

/-- Prescribing the finite characters once, at scale one, handles every scale
    in this progression. Only real occurrence is required along it. -/
theorem corrected_common (T : CentralTests s K) (U : CentralTests s L)
    (u : InfinitePlace K) (t : InfinitePlace L)
    (h : ∀ B : ℕ, ∃ q ≥ B, P.Occurs (1 + jointPeriod T U * q)) :
    CommonScales P u (T.corrected P u 1) t (U.corrected P t 1) := by
  intro B
  obtain ⟨q, hq, hx⟩ := h (max B (2 * P.bound + 1))
  have hgt := Nat.le_mul_of_pos_left q (jointPeriod_pos T U)
  have hn : 2 * P.bound < 1 + jointPeriod T U * q := by omega
  have hs := Problem.scaled_separated hn
  have ht : Balanced P u (T.corrected P u 1) (1 + jointPeriod T U * q) := by
    rw [jointPeriod, mul_assoc]
    apply (balanced_period _).mpr (T.balanced_corrected P u 1)
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu : Balanced P t (U.corrected P t 1) (1 + jointPeriod T U * q) := by
    rw [jointPeriod, mul_assoc]
    apply (balanced_period _).mpr (U.balanced_corrected P t 1)
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact ⟨_, by omega, ⟨by omega, hs, ht, hx⟩, by omega, hs, hu, hx⟩

/-- When the two finite restrictions may be chosen, no prescribed progression
    of real occurrences is needed. A single simultaneous correction suffices. -/
theorem exists_corrections_iff :
    (∃ r : Fin (jointPeriod T U),
      CommonScales P u (T.corrected P u r) t (U.corrected P t r)) ↔
    ∀ B : ℕ, ∃ n ≥ B, P.Occurs n := by
  constructor
  · rintro ⟨r, hr⟩ B
    obtain ⟨n, hn, ha, _⟩ := hr B
    exact ⟨n, hn, ha.2.2.2⟩
  · intro h
    have hm : ∃ᶠ n : ℕ in atTop, ∃ r : Fin (jointPeriod T U),
        n % jointPeriod T U = r.val ∧ P.Occurs n := by
      apply frequently_atTop.mpr
      intro B
      obtain ⟨n, hn, hx⟩ := h B
      exact ⟨n, hn, ⟨_, Nat.mod_lt n (jointPeriod_pos T U)⟩, rfl, hx⟩
    obtain ⟨r, hr⟩ := frequently_exists.mp hm
    exact ⟨r, commonScales_iff.mpr ⟨r, T.balanced_corrected P u r,
      U.balanced_corrected P t r, frequently_atTop.mp hr⟩⟩

/-- Choose the two restrictions before requiring any single-field prescription.
    Those prescriptions must realize the corrections with their finite bounds. -/
theorem synchronize_corrected [IsTotallyReal K] [IsTotallyReal L]
    (sync : SynchronizationStatement.{k,a,w,l,b})
    (P : Problem D) (d : ℕ) (hd : 1 < d)
    (u : InfinitePlace K) (H : Setting.{k,a} s K) (T : CentralTests s K)
    (t : InfinitePlace L) (J : Setting.{l,b} s L) (U : CentralTests s L)
    (hK : Module.finrank ℚ K = d) (hL : Module.finrank ℚ L = d + 1)
    (h : ∀ B : ℕ, ∃ n ≥ B, P.Occurs n) :
    ∃ r : Fin (jointPeriod T U),
      CommonScales P u (T.corrected P u r) t (U.corrected P t r) ∧
      (SingleFieldStatement P u H (T.corrected P u r) →
       SingleFieldStatement P t J (U.corrected P t r) →
       Synchronized P d u H (T.corrected P u r) t J (U.corrected P t r)) := by
  obtain ⟨r, hr⟩ := (exists_corrections_iff (T := T) (U := U) (u := u) (t := t)).mpr h
  exact ⟨r, hr, sync P d hd u H _ t J _ hK hL (identification D) hr⟩

end Langlands.Endoscopy.Real.ProductGlobalization
