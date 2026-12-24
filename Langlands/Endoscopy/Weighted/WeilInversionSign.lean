import Langlands.Endoscopy.Weighted.PinnedArgument

/-! # A common scalar for the asymmetric Weil inversion signs -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.WeilInversion
open PinnedArgument

variable (m : Prop) (x : ℂˣ)

/-- Exponents in the ambient and endoscopic coroot products. -/
def ambient (m : Prop) : ℕ := if m then 2 else 1

def endoscopic : ℕ := if x = 1 then ambient m else if m ∧ x = -1 then 1 else 0

def sign : ℂˣ := (-1 : ℂˣ) ^ ambient m / (-1 : ℂˣ) ^ endoscopic m x

theorem sign_sq : sign m x ^ 2 = 1 := by
  have h (n : ℕ) : ((-1 : ℂˣ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  rw [sign, div_pow, h, h, div_one]

theorem inv_neg : x⁻¹ = -1 ↔ x = -1 := by
  constructor
  · intro h
    simpa using congrArg Inv.inv h
  · rintro rfl; simp

theorem sign_inv : sign m x⁻¹ = sign m x := by simp [sign,endoscopic,inv_neg]

theorem sign_power : sign m (x ^ exponent m) = sign m x := by
  by_cases h : m <;> simp [exponent,h,sign_inv]

theorem at_signs (h : x = 1 ∨ x = -1) : sign m x * x = 1 := by
  rcases h with rfl | rfl
  · simp [sign,endoscopic]
  · have hn : (-1 : ℂˣ) ≠ 1 := by
      intro he
      have := congrArg Units.val he
      norm_num at this
    by_cases hm : m <;> simp [sign,endoscopic,ambient,hm,hn]

theorem add_ne_zero : 1 + ((sign m x * x : ℂˣ) : ℂ) ≠ 0 := by
  intro h
  have he : sign m x * x = -1 := Units.ext (eq_neg_of_add_eq_zero_right h)
  have hs : x ^ 2 = 1 := by
    have e := congrArg (· ^ 2) he
    simpa [mul_pow,sign_sq] using e
  have ht : x = 1 ∨ x = -1 := by
    have e : (x : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hs, Units.val_one]
    rcases sq_eq_one_iff.mp e with he | he
    · exact Or.inl (Units.ext he)
    · exact Or.inr (Units.ext he)
  rw [at_signs m x ht,Units.val_one] at h
  norm_num at h

/-- Half the sum of one and the signed root value. -/
def argument : ℂˣ := Units.mk0 ((1 + ((sign m x * x : ℂˣ) : ℂ)) / 2)
  (div_ne_zero (add_ne_zero m x) two_ne_zero)

theorem argument_one (h : x = 1 ∨ x = -1) : argument m x = 1 := by
  apply Units.ext
  rw [argument,Units.val_mk0,at_signs m x h,Units.val_one]
  norm_num

theorem argument_ratio : argument m x / argument m x⁻¹ = sign m x * x := by
  rw [div_eq_iff_eq_mul]
  apply Units.ext
  have he : (sign m x : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, sign_sq, Units.val_one]
  simp only [argument,Units.val_mk0,sign_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp
  ring_nf
  rw [he]
  ring

/-- Scalar in the original dual root coordinate for a common inversion.
Both the dual root and coroot are inverted on the original copy. -/
def common (c : Bool) : ℂˣ :=
  if c then argument m (x ^ exponent m) else (argument m (x ^ exponent m)⁻¹)⁻¹

def change (c : Bool) : ℂˣ := if c then argument m (x ^ exponent m)⁻¹ else 1

theorem common_at_signs (h : x = 1 ∨ x = -1) (c : Bool) : common m x c = 1 := by
  have he : x ^ exponent m = x := by
    rcases h with rfl | rfl <;> by_cases hm : m <;> simp [exponent,hm]
  have hf : x⁻¹ = x := by rcases h with rfl | rfl <;> simp
  simp [common,he,hf,argument_one m x h]

/-- The two copy flags are those at a place and its inverse translate. -/
theorem copy_formula (c d : Bool) :
    (if c && !d then sign m x * x ^ exponent m else 1) =
      (if c != d then common m x c else 1) * ((change m x c)⁻¹ * change m x d) := by
  have he := argument_ratio m (x ^ exponent m)
  rw [sign_power] at he
  cases c <;> cases d <;> simp [common,change,← he,div_eq_mul_inv]

end Langlands.Endoscopy.Weighted.WeilInversion
