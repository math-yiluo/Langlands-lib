import Langlands.Endoscopy.Real.ProductRealImage

/-! # Central characters on the orthogonal plane coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open NumberField Parameter CM

universe u v w
variable {s : Shape} {D : RealData.{w} s}

/-- Torus coordinates on the tested centre. `shift` records the fixed character
in the denominator. Only the varying coordinates need a common exponent. -/
structure CentreChart (D : RealData s) where
  coord : Orthogonal s → D.Z →* ℂˣ
  shift : D.Z →* ℂˣ
  period : ℕ
  positive : 0 < period
  torsion : ∀ i, coord i ^ period = 1

namespace CentreChart

variable (C : CentreChart D) (P : Problem D) {n : ℕ}

def weight (k : s.I → ℕ) : D.Z →* ℂˣ := ∏ i : Orthogonal s, C.coord i ^ (k i.val / 2)

/-- Agreement with the central character on actual discrete classes. -/
def Reads : Prop :=
  ∀ (x : RealSum) (k : s.I → ℕ), Discrete D x k → D.centre x = C.weight k / C.shift

theorem weight_scaled (n : ℕ) : C.weight (P.scaled n) = C.weight P.mu ^ n := by
  obtain ⟨_, hx⟩ := P.base
  unfold weight
  erw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hw := hx.weights i.val
  rw [i.property] at hw
  obtain ⟨m, hm⟩ := hw.2
  erw [Problem.scaled, hm, mul_add, ← pow_mul]
  congr 1
  rw [show (m + m) / 2 = m by omega, mul_comm m]
  omega

theorem weight_pow : C.weight P.mu ^ C.period = 1 := by
  unfold weight
  erw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  erw [← pow_mul, mul_comm, pow_mul, C.torsion, one_pow]

theorem occurs_iff (hC : C.Reads) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (n : ℕ) : P.Occurs n ↔ Odd n ∧ C.weight P.mu ^ n / C.shift = P.auxiliaryCharacter := by
  rw [P.occurs_iff_centre hs hc]
  refine and_congr_right fun hn => ?_
  obtain ⟨_, hx⟩ := P.base
  erw [hC _ _ (hx.scale hn (P.image_of_odd hs hc hn)), C.weight_scaled P]

theorem occurs_period (hC : C.Reads) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    {m : ℕ} (hm : C.period ∣ m) : P.Occurs (n + 2 * m) ↔ P.Occurs n := by
  erw [C.occurs_iff P hC hs hc, C.occurs_iff P hC hs hc, pow_add]
  obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hm 2
  have he : C.weight P.mu ^ (2 * m) = 1 := by erw [ha, pow_mul, C.weight_pow P, one_pow]
  erw [he, mul_one, Nat.odd_iff, Nat.odd_iff]
  exact and_congr_left' (by omega)

variable {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
  (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L)

/-- One simultaneous occurrence suffices, even when its weights are too small
for the separation bound. -/
theorem common (hC : C.Reads) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (ht : Balanced P u₀ T n) (hu : Balanced P t U n) (hn : P.Occurs n) :
    CommonScales P u₀ T t U := by
  intro B
  let b := max B (2 * P.bound + 1)
  let m := T.modulus * U.modulus * C.period * b
  have hm : b ≤ m := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.mul_pos T.modulus_pos U.modulus_pos) C.positive)
  have hi : 2 * P.bound < n + 2 * m := by unfold b at hm; omega
  have hsep := Problem.scaled_separated hi
  have ht' := (balanced_period (m := m) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)).mpr ht
  have hu' := (balanced_period (m := m) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)).mpr hu
  have hx := (C.occurs_period P hC hs hc (m := m)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr hn
  exact ⟨_, by unfold b at hm; omega, ⟨by omega, hsep, ht', hx⟩, by omega, hsep, hu', hx⟩

/-- A finite test for the existence of arbitrarily large simultaneous scales. -/
theorem common_iff (hC : C.Reads) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard) :
    CommonScales P u₀ T t U ↔
      ∃ r : Fin (2 * (T.modulus * U.modulus * C.period)), Balanced P u₀ T r ∧
        Balanced P t U r ∧ Odd r.val ∧ C.weight P.mu ^ r.val / C.shift = P.auxiliaryCharacter := by
  constructor
  · intro h
    obtain ⟨n, _, h₁, h₂⟩ := h 0
    let m := T.modulus * U.modulus * C.period
    have hp : 0 < m := Nat.mul_pos (Nat.mul_pos T.modulus_pos U.modulus_pos) C.positive
    let r := n % (2 * m)
    let q := n / (2 * m)
    have he : r + 2 * (m * q) = n := by rw [← mul_assoc]; exact Nat.mod_add_div _ _
    have ht : T.modulus ∣ m * q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hu : U.modulus ∣ m * q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hd : C.period ∣ m * q := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine ⟨⟨r, Nat.mod_lt _ (by omega)⟩, (balanced_period ht).mp ?_,
      (balanced_period hu).mp ?_, (C.occurs_iff P hC hs hc r).mp ((C.occurs_period P hC hs hc hd).mp ?_)⟩
    · change Balanced P u₀ T (r + 2 * (m * q)); rw [he]; exact h₁.2.2.1
    · change Balanced P t U (r + 2 * (m * q)); rw [he]; exact h₂.2.2.1
    · rw [he]; exact h₁.2.2.2
  · rintro ⟨r, ht, hu, hr⟩
    exact C.common P T U u₀ t hC hs hc ht hu ((C.occurs_iff P hC hs hc r).mpr hr)

theorem corrected (hC : C.Reads) (hs : DirectSumLStatement.{0}) (hc : D.AcceptsStandard)
    (h : C.weight P.mu / C.shift = P.auxiliaryCharacter) :
    CommonScales P u₀ (T.corrected P u₀ 1) t (U.corrected P t 1) := by
  exact C.common P _ _ u₀ t hC hs hc (T.balanced_corrected P u₀ 1)
    (U.balanced_corrected P t 1) ((C.occurs_iff P hC hs hc 1).mpr ⟨odd_one, by erw [pow_one]; exact h⟩)

end CentreChart
end Langlands.Endoscopy.Real.ProductGlobalization
