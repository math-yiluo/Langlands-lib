import Langlands.Endoscopy.Packet.CuspidalDerivative
import Mathlib.Tactic.Ring

/-! # Untwisted cuspidal derivatives of unitary inductions -/

namespace Langlands.Endoscopy.ECR
open scoped Classical
variable {U : Type*} {F A : Module.End ℕ (U →₀ ℕ)} {c : ℕ}

/-- The cuspidal projection of the structure formula at exponent zero.
The two GL ends contribute to the same class in the self-dual case. -/
structure UnitaryDerivative (F A : Module.End ℕ (U →₀ ℕ)) (c : ℕ) : Prop where
  commute : ∀ v, F (A v) = A (F v) + c • v

namespace UnitaryDerivative
variable (H : UnitaryDerivative F A c)
include H

theorem power (n : ℕ) (v : U →₀ ℕ) :
    (F ^ (n+1)) (A v) = A ((F ^ (n+1)) v) + ((n+1)*c) • (F ^ n) v := by
  induction n with
  | zero => simpa using H.commute v
  | succ n ih =>
    have he : (n+1+1)*c = c + (n+1)*c := by ring
    rw [pow_succ' F (n+1),Module.End.mul_apply,ih,map_add,H.commute,map_smul,
      Module.End.mul_apply, ← Module.End.mul_apply F (F ^ n), ← pow_succ', he, add_smul,
      add_assoc]

/-- The undivided highest power after `l` further inductions. -/
theorem iterate {n m : ℕ} {v w : U →₀ ℕ} (hw : F w = 0)
    (hv : (F ^ n) v = (n.factorial * m) • w) (l : ℕ) :
    (F ^ (n+l)) ((A ^ l) v) = ((n+l).factorial * (c ^ l * m)) • w := by
  induction l with
  | zero => simpa using hv
  | succ l ih =>
    have hz : (F ^ (n+l+1)) ((A ^ l) v) = 0 := by
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,hw,smul_zero]
    rw [pow_succ' A, Module.End.mul_apply, ← Nat.add_assoc, H.power, hz, map_zero,
      zero_add, ih, smul_smul, Nat.factorial_succ, pow_succ]
    congr 1
    ring

/-- This formula concerns the entire induced class, before selecting a summand. -/
theorem whole (v : U →₀ ℕ) (hz : F v = 0) (k : ℕ) :
    (F ^ k) ((A ^ k) v) = (k.factorial * c ^ k) • v := by
  simpa using H.iterate (n := 0) (m := 1) (v := v) hz (by simp) k

/-- For a constituent detected by reciprocity, its first derivative is a
positive multiple of the inducing class when that class is reduced. -/
theorem constituent {p r : U} (hr : F (Finsupp.single r 1) = 0)
    (hp : Finsupp.single p 1 ≤ A (Finsupp.single r 1))
    (hl : Finsupp.single r 1 ≤ F (Finsupp.single p 1)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ c ∧ F (Finsupp.single p 1) = Finsupp.single r m := by
  obtain ⟨v,hv⟩ := exists_add_of_le hp
  have ht := H.commute (Finsupp.single r 1)
  rw [hv, map_add, hr, map_zero, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one] at ht
  have hu : F (Finsupp.single p 1) ≤ Finsupp.single r c := by
    rw [← ht]
    exact fun _ => Nat.le_add_right _ _
  refine ⟨_,Finsupp.single_le_iff.mp hl,?_,?_⟩
  · simpa using hu r
  ext u
  by_cases h : u = r
  · subst u; simp
  · have h0 := hu u
    rw [Finsupp.single_eq_of_ne h] at h0 ⊢
    exact Nat.eq_zero_of_le_zero h0

end UnitaryDerivative

/-- If the first unitary induction has two summands and both are detected
by reciprocity, each has coefficient one at the inducing class. -/
theorem UnitaryDerivative.split (H : UnitaryDerivative F A 2) {r p q : U}
    (hr : F (Finsupp.single r 1) = 0)
    (hs : A (Finsupp.single r 1) = Finsupp.single p 1 + Finsupp.single q 1)
    (hp : Finsupp.single r 1 ≤ F (Finsupp.single p 1))
    (hq : Finsupp.single r 1 ≤ F (Finsupp.single q 1)) :
    F (Finsupp.single p 1) = Finsupp.single r 1 ∧ F (Finsupp.single q 1) = Finsupp.single r 1 := by
  have he := H.commute (Finsupp.single r 1)
  rw [hs,map_add,hr,map_zero,zero_add,two_smul] at he
  have hz (u : U) := DFunLike.congr_fun he u
  simp only [Finsupp.add_apply] at hz
  constructor <;> ext u <;> specialize hz u <;> have := hp u <;> have := hq u <;> omega

/-- After the initial split, the coefficient on one of its two summands
has one fewer factor of two than that on the entire induction. -/
theorem UnitaryDerivative.after_split (H : UnitaryDerivative F A 2) {r p q : U}
    (hr : F (Finsupp.single r 1) = 0)
    (hs : A (Finsupp.single r 1) = Finsupp.single p 1 + Finsupp.single q 1)
    (hp : Finsupp.single r 1 ≤ F (Finsupp.single p 1))
    (hq : Finsupp.single r 1 ≤ F (Finsupp.single q 1)) (l : ℕ) :
    (F ^ (l+1)) ((A ^ l) (Finsupp.single p 1)) = Finsupp.single r ((l+1).factorial * 2^l) := by
  have h := (H.split hr hs hp hq).1
  simpa only [add_comm 1 l,mul_one,Finsupp.smul_single,smul_eq_mul] using
    H.iterate (n := 1) (m := 1) (v := Finsupp.single p 1) hr (by simpa using h) l

end Langlands.Endoscopy.ECR
