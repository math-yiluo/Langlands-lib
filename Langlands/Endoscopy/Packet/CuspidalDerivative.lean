import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Module.End
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! # A highest derivative in the positive cone of the Grothendieck group -/

namespace Langlands.Endoscopy.Packet
open scoped Classical
variable {A : Type*}

/-- `F` differentiates once and `G` induces once with a fixed cuspidal.
The first identity is the one-cuspidal specialization of Tadić's formula
in the non-conjugate-self-dual case. The second is a constituent consequence
of Frobenius reciprocity. -/
structure CuspidalDerivative (F G : Module.End ℕ (A →₀ ℕ)) : Prop where
  commute : ∀ v, F (G v) = G (F v) + v
  lift : ∀ p, F (Finsupp.single p 1) ≠ 0 → ∃ q,
    Finsupp.single q 1 ≤ F (Finsupp.single p 1) ∧ Finsupp.single p 1 ≤ G (Finsupp.single q 1)

namespace CuspidalDerivative
variable {F G : Module.End ℕ (A →₀ ℕ)} (h : CuspidalDerivative F G)

private theorem mono (T : Module.End ℕ (A →₀ ℕ)) : Monotone T := by
  intro v w h
  obtain ⟨z,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact fun a => Nat.le_add_right _ _

private theorem zero_of_le_zero {v : A →₀ ℕ} (hv : v ≤ 0) : v = 0 := by
  ext a
  exact Nat.eq_zero_of_le_zero (hv a)

include h

theorem pow_induce (n : ℕ) (v : A →₀ ℕ) :
    (F ^ (n+1)) (G v) = G ((F ^ (n+1)) v) + (n+1) • (F ^ n) v := by
  induction n with
  | zero => simpa using h.commute v
  | succ n ih =>
    rw [pow_succ' F (n+1), Module.End.mul_apply, ih, map_add, h.commute, map_smul,
      Module.End.mul_apply, ← Module.End.mul_apply F (F ^ n), ← pow_succ', add_assoc, add_comm ((F ^ (n+1)) v),
      ← succ_nsmul]

theorem reduced_induce (v : A →₀ ℕ) (hz : F v = 0) (n : ℕ) :
    F ((G ^ (n+1)) v) = (n+1) • (G ^ n) v := by
  induction n with
  | zero => simp [h.commute, hz]
  | succ n ih =>
    rw [pow_succ' G (n+1), Module.End.mul_apply, h.commute, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ', ← succ_nsmul]

theorem factorial (v : A →₀ ℕ) (hz : F v = 0) (n : ℕ) :
    (F ^ n) ((G ^ n) v) = n.factorial • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ F, Module.End.mul_apply, h.reduced_induce v hz n, map_smul, ih,
      smul_smul, Nat.factorial_succ]

/-- Lift a constituent all the way to a reduced label, using only the
one-step lifting property. -/
theorem extract (k : ℕ) (p : A) (hz : (F ^ (k+1)) (Finsupp.single p 1) = 0)
    (hn : (F ^ k) (Finsupp.single p 1) ≠ 0) : ∃ q,
    F (Finsupp.single q 1) = 0 ∧ Finsupp.single q 1 ≤ (F ^ k) (Finsupp.single p 1) ∧
    Finsupp.single p 1 ≤ (G ^ k) (Finsupp.single q 1) := by
  induction k generalizing p with
  | zero => exact ⟨p, by simpa using hz, by simp, by simp⟩
  | succ n ih =>
    have hf : F (Finsupp.single p 1) ≠ 0 := by
      intro e
      exact hn (by rw [pow_succ, Module.End.mul_apply, e, map_zero])
    obtain ⟨r, hr, hp⟩ := h.lift _ hf
    have hrz := mono (F ^ (n+1)) hr
    rw [← Module.End.mul_apply, ← pow_succ, hz] at hrz
    have hrn : (F ^ n) (Finsupp.single r 1) ≠ 0 := by
      intro e
      have hh := mono (F ^ (n+1)) hp
      rw [h.pow_induce, e, smul_zero, add_zero, zero_of_le_zero hrz, map_zero] at hh
      exact hn (zero_of_le_zero hh)
    obtain ⟨q, hq, hqr, hrq⟩ := ih r (zero_of_le_zero hrz) hrn
    refine ⟨q, hq, ?_, ?_⟩
    · rw [pow_succ, Module.End.mul_apply]
      exact hqr.trans (mono _ hr)
    · rw [pow_succ', Module.End.mul_apply]
      exact hp.trans (mono _ hrq)

/-- Divisibility by the factorial upgrades the single-constituent bound
to exact multiplicity for the undivided power. -/
theorem highest (k : ℕ) (p : A) (hz : (F ^ (k+1)) (Finsupp.single p 1) = 0)
    (hn : (F ^ k) (Finsupp.single p 1) ≠ 0)
    (hd : ∀ q, k.factorial ∣ (F ^ k) (Finsupp.single p 1) q) :
    ∃ q, (F ^ k) (Finsupp.single p 1) = k.factorial • Finsupp.single q 1 := by
  obtain ⟨q, hq, hqp, hpq⟩ := h.extract k p hz hn
  have hu := mono (F ^ k) hpq
  rw [h.factorial _ hq] at hu
  refine ⟨q, le_antisymm hu ?_⟩
  rw [Finsupp.smul_single, Finsupp.single_le_iff, smul_eq_mul, mul_one]
  exact Nat.le_of_dvd (Finsupp.single_le_iff.mp hqp) (hd q)

/-- Two labels with equal power derivatives, one at its highest order,
coincide by the multiplicity bound in the same induced representation. -/
theorem unique (k : ℕ) (p p' : A) (hz : (F ^ (k+1)) (Finsupp.single p 1) = 0)
    (hn : (F ^ k) (Finsupp.single p 1) ≠ 0)
    (he : (F ^ k) (Finsupp.single p 1) = (F ^ k) (Finsupp.single p' 1))
    (hd : ∀ q, k.factorial ∣ (F ^ k) (Finsupp.single p 1) q) : p = p' := by
  obtain ⟨q, hq, hqp, hpq⟩ := h.extract k p hz hn
  have hz' : (F ^ (k+1)) (Finsupp.single p' 1) = 0 := by
    rw [pow_succ', Module.End.mul_apply, ← he, ← Module.End.mul_apply, ← pow_succ', hz]
  obtain ⟨r, _, hrp, hpr⟩ := h.extract k p' hz' (he ▸ hn)
  have hu := mono (F ^ k) hpq
  rw [h.factorial _ hq] at hu
  have er : r = q := by
    rw [← he] at hrp
    have hr := Finsupp.single_le_iff.mp (hrp.trans hu)
    by_contra e
    simp [Ne.symm e] at hr
  subst r
  by_contra hne
  have hs : Finsupp.single p 1 + Finsupp.single p' 1 ≤ (G ^ k) (Finsupp.single q 1) := by
    intro a
    by_cases ea : p = a
    · have eb : p' ≠ a := fun e => hne (ea.trans e.symm)
      simpa [eb] using hpq a
    · simpa [ea] using hpr a
  have hu' := mono (F ^ k) hs
  rw [map_add, h.factorial _ hq, ← he] at hu'
  have hle := hu' q
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at hle
  have hpos := Finsupp.single_le_iff.mp hqp
  have hlow := Nat.le_of_dvd hpos (hd q)
  omega

end CuspidalDerivative
end Langlands.Endoscopy.Packet
