import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # The restricted root factors of twisted transfer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

/-- The four cases in Mœglin–Waldspurger I.2.2, indexed by indivisible
restricted roots. In case (c) the double is the type 3 root. -/
inductive RestrictedRootCase
  | ordinary
  | squared
  | doubled
  | omitted
  deriving DecidableEq

/-- `multipliable` distinguishes type 2 from type 1, and `s` is the value of
`N α̂` on the endoscopic element. -/
def restrictedRootCase (multipliable : Bool) (s : ℂˣ) : RestrictedRootCase :=
  if s = 1 then .omitted
  else if multipliable then (if s = -1 then .doubled else .squared)
  else .ordinary

/-- Data used to evaluate one orbit's contribution. The character is extended
by zero. The root field can vary with the orbit. -/
structure RootFactor (E : Type*) [Field E] where
  kind : RestrictedRootCase
  a : Eˣ
  χ : E →*₀ ℂ

namespace RootFactor
variable {E : Type*} [Field E] (r : RootFactor E)

/-- `ν` denotes the value of the root norm, before the squaring in case (b). -/
def argument (ν : E) : E :=
  match r.kind with
  | .ordinary => (ν - 1) / r.a.val
  | .squared => (ν ^ 2 - 1) / r.a.val
  | .doubled => ν + 1
  | .omitted => 1

/-- The factor in the product of Mœglin–Waldspurger I.2.2. -/
def mw (ν : E) : ℂ := r.χ (r.argument ν)

/-- The factor with the division by two of Waldspurger's erratum. -/
def corrected (ν : E) : ℂ :=
  r.χ (if r.kind = .doubled then (ν + 1) / 2 else r.argument ν)

/-- The change on moving the correction from the explicit roots into the
splitting invariant. -/
def correction : ℂ := if r.kind = .doubled then r.χ 2 else 1

/-- Nonvanishing conditions exactly where a root argument is used. -/
def Regular (ν : E) : Prop :=
  match r.kind with
  | .ordinary => ν - 1 ≠ 0
  | .squared => ν - 1 ≠ 0 ∧ ν + 1 ≠ 0
  | .doubled => ν + 1 ≠ 0
  | .omitted => True

theorem mw_ne_zero_iff (ν : E) : r.mw ν ≠ 0 ↔ r.Regular ν := by
  unfold mw argument Regular
  cases r.kind <;> simp [show ν ^ 2 - 1 = (ν - 1) * (ν + 1) by ring]

theorem corrected_eq (ν : E) : r.corrected ν = r.mw ν / r.correction := by
  by_cases h : r.kind = .doubled
  · simp [corrected, h, mw, argument, correction, map_div₀]
  · simp [corrected, h, mw, correction]

theorem correction_ne_zero [CharZero E] : r.correction ≠ 0 := by
  unfold correction
  split <;> simp

theorem corrected_ne_zero_iff [CharZero E] (ν : E) : r.corrected ν ≠ 0 ↔ r.Regular ν := by
  rw [r.corrected_eq, div_ne_zero_iff, r.mw_ne_zero_iff, and_iff_left r.correction_ne_zero]

/-- On a symmetric orbit the automorphism carrying the root to its negative
inverts the character. This also applies to the trivial asymmetric choice. -/
theorem correction_sq [CharZero E] (τ : E ≃+* E)
    (h : ∀ z : E, r.χ (τ z) = (r.χ z)⁻¹) : r.correction ^ 2 = 1 := by
  unfold correction
  split
  · have ht := h 2
    rw [map_ofNat] at ht
    rw [sq, ← div_inv_eq_mul, ← ht, div_self (by simp)]
  · simp

/-- The two choices of unramified χ-data on nonzero elements. The values
of `v` at zero are immaterial. -/
def Unramified (v : E → ℤ) : Prop :=
  (∀ z : E, z ≠ 0 → r.χ z = 1) ∨ (∀ z : E, z ≠ 0 → r.χ z = (-1 : ℂ) ^ v z)

variable {r} {v : E → ℤ}

theorem Unramified.apply_even (h : r.Unramified v) {z : E} (hz : z ≠ 0)
    (he : Even (v z)) : r.χ z = 1 := by
  rcases h with h | h
  · exact h z hz
  · obtain ⟨m, hm⟩ := he
    rw [h z hz, hm, ← two_mul, zpow_mul]
    norm_num

theorem Unramified.correction_eq_one [CharZero E] (h : r.Unramified v)
    (h2 : v 2 = 0) : r.correction = 1 := by
  unfold correction
  split
  · exact h.apply_even two_ne_zero (by rw [h2]; exact ⟨0, rfl⟩)
  · rfl

/-- Arithmetic part of the adaptedness test of Waldspurger §2.7. -/
theorem Unramified.mw_eq_one (h : r.Unramified v) (ha : v r.a = 0) {ν : E}
    (hreg : r.Regular ν) (hm : ν - 1 ≠ 0 → Even (v (ν - 1)))
    (hp : ν + 1 ≠ 0 → Even (v (ν + 1))) : r.mw ν = 1 := by
  have hu := h.apply_even r.a.ne_zero (show Even (v r.a) by rw [ha]; exact ⟨0, rfl⟩)
  unfold mw argument
  unfold Regular at hreg
  cases he : r.kind <;> simp only [he] at hreg ⊢
  · rw [map_div₀, hu, h.apply_even hreg (hm hreg), div_one]
  · rw [show ν ^ 2 - 1 = (ν - 1) * (ν + 1) by ring, map_div₀, map_mul, hu,
      h.apply_even hreg.1 (hm hreg.1), h.apply_even hreg.2 (hp hreg.2), mul_one, div_one]
  · exact h.apply_even hreg (hp hreg)
  · exact map_one _

theorem Unramified.corrected_eq_one [CharZero E] (h : r.Unramified v) (ha : v r.a = 0)
    (h2 : v 2 = 0) {ν : E} (hreg : r.Regular ν) (hm : ν - 1 ≠ 0 → Even (v (ν - 1)))
    (hp : ν + 1 ≠ 0 → Even (v (ν + 1))) : r.corrected ν = 1 := by
  rw [r.corrected_eq, h.correction_eq_one h2, h.mw_eq_one ha hreg hm hp, div_one]

end RootFactor

section Product
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Field (E i)]
  (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i)

/-- Product over Galois orbits of indivisible restricted roots. -/
def mwDeltaII : ℂ := ∏ i, (r i).mw (ν i)

def correctedDeltaII : ℂ := ∏ i, (r i).corrected (ν i)

def typeThreeCorrection : ℂ := ∏ i, (r i).correction

theorem correctedDeltaII_eq : correctedDeltaII r ν = mwDeltaII r ν / typeThreeCorrection r := by
  simp only [correctedDeltaII, RootFactor.corrected_eq, Finset.prod_div_distrib, mwDeltaII,
    typeThreeCorrection]

theorem mwDeltaII_ne_zero (h : ∀ i, (r i).Regular (ν i)) : mwDeltaII r ν ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => ((r i).mw_ne_zero_iff _).mpr (h i)

theorem typeThreeCorrection_sq [∀ i, CharZero (E i)] (τ : ∀ i, E i ≃+* E i)
    (h : ∀ i z, (r i).χ (τ i z) = ((r i).χ z)⁻¹) : typeThreeCorrection r ^ 2 = 1 := by
  unfold typeThreeCorrection
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => (r i).correction_sq (τ i) (h i)

/-- On an adapted pair with the unramified data, the two products and
also the change to the splitting invariant are trivial. -/
theorem deltaII_adapted [∀ i, CharZero (E i)] (v : ∀ i, E i → ℤ)
    (hχ : ∀ i, (r i).Unramified (v i)) (ha : ∀ i, v i (r i).a = 0)
    (h2 : ∀ i, v i 2 = 0) (hreg : ∀ i, (r i).Regular (ν i))
    (hm : ∀ i, ν i - 1 ≠ 0 → Even (v i (ν i - 1)))
    (hp : ∀ i, ν i + 1 ≠ 0 → Even (v i (ν i + 1))) :
    mwDeltaII r ν = 1 ∧ correctedDeltaII r ν = 1 ∧ typeThreeCorrection r = 1 := by
  have hmw : mwDeltaII r ν = 1 := Finset.prod_eq_one fun i _ =>
    (hχ i).mw_eq_one (ha i) (hreg i) (hm i) (hp i)
  have hc : typeThreeCorrection r = 1 := Finset.prod_eq_one fun i _ =>
    (hχ i).correction_eq_one (h2 i)
  exact ⟨hmw, by rw [correctedDeltaII_eq, hmw, hc, div_one], hc⟩

/-- Moving the correction in the classical convention Δ′, omitting ΔIV. -/
theorem deltaPrime_move_correction (I III : ℂ) :
    (typeThreeCorrection r * I * III)⁻¹ * mwDeltaII r ν = (I * III)⁻¹ * correctedDeltaII r ν := by
  rw [correctedDeltaII_eq, mul_assoc, mul_inv, div_eq_mul_inv]
  ring

/-- Moving the correction in the renormalized convention ΔD, omitting ΔIV. -/
theorem deltaD_move_correction (I III : ℂ) :
    typeThreeCorrection r * I * (mwDeltaII r ν)⁻¹ * III = I * (correctedDeltaII r ν)⁻¹ * III := by
  rw [correctedDeltaII_eq, inv_div, div_eq_mul_inv]
  ring

end Product
end Langlands.Endoscopy.Weighted
