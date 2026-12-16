import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-! # Iterating a Jacquet identity with two endoscopic factors -/

noncomputable section
namespace Langlands.Endoscopy.Packet
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]

/-- Derivative of order `n` on a space containing the successive ranks. -/
def divided (F : Module.End ℂ X) (n : ℕ) : Module.End ℂ X :=
  (n.factorial : ℂ)⁻¹ • F ^ n

@[simp] theorem divided_zero (F : Module.End ℂ X) : divided F 0 = 1 := by simp [divided]

@[simp] theorem divided_one (F : Module.End ℂ X) : divided F 1 = F := by simp [divided]

namespace DividedTransfer
variable (F : Module.End ℂ X) (G : Module.End ℂ Y) (D : Module.End ℂ Z)
    (T : X →ₗ[ℂ] Y →ₗ[ℂ] Z)

private def left : Module.End ℂ (X →ₗ[ℂ] Y →ₗ[ℂ] Z) where
  toFun t := t.comp F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def right : Module.End ℂ (X →ₗ[ℂ] Y →ₗ[ℂ] Z) where
  toFun t := (t.flip.comp G).flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem left_pow (n : ℕ) (x : X) (y : Y) :
    (left F ^ n) T x y = T ((F ^ n) x) y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ F]
    exact ih (F x)

private theorem right_pow (n : ℕ) (x : X) (y : Y) :
    (right G ^ n) T x y = T x ((G ^ n) y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ G]
    exact ih (G y)

/-- The commutative diagram in order one, evaluated on pure tensors. -/
def Compatible : Prop := ∀ x y, D (T x y) = T (F x) y + T x (G y)

variable {F G D T}

theorem Compatible.iterate (h : Compatible F G D T) (n : ℕ) (x : X) (y : Y) :
    (D ^ n) (T x y) = ∑ p ∈ Finset.antidiagonal n,
      n.choose p.1 • T ((F ^ p.1) x) ((G ^ p.2) y) := by
  have it (k : ℕ) (a : X) (b : Y) :
      (D ^ k) (T a b) = ((left (Y := Y) (Z := Z) F + right (X := X) (Z := Z) G) ^ k) T a b := by
    induction k generalizing a b with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ D, Module.End.mul_apply, h, map_add, ih, ih, pow_succ']
      rfl
  have comm : Commute (left (Y := Y) (Z := Z) F) (right G) := rfl
  rw [it, comm.add_pow']
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, left_pow, right_pow]

private theorem above {a n : ℕ} {x : X} (ha : divided F (a+1) x = 0) (h : a < n) :
    (F ^ n) x = 0 := by
  have hne : (↑(a+1).factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hz := (smul_eq_zero.mp (show (↑(a+1).factorial : ℂ)⁻¹ • (F^(a+1)) x = 0 from ha)).resolve_left hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  rw [hm, add_comm, pow_add, Module.End.mul_apply, hz, map_zero]

/-- For two upper bounds on the derivative orders, only the top pair can
contribute in their sum degree. Divided powers remove the binomial coefficient. -/
theorem Compatible.highest (h : Compatible F G D T) {a b : ℕ} {x : X} {y : Y}
    (ha : divided F (a+1) x = 0) (hb : divided G (b+1) y = 0) :
    divided D (a+b) (T x y) = T (divided F a x) (divided G b y) := by
  have hn : (↑(a+b).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have he : ((a+b).choose a : ℂ) * (a.factorial : ℂ) * (b.factorial : ℂ) = ↑(a+b).factorial := by
    exact_mod_cast (show (a+b).choose a * a.factorial * b.factorial = (a+b).factorial by
      rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial])
  simp only [divided, LinearMap.smul_apply, h.iterate, map_smul]
  rw [Finset.sum_eq_single_of_mem (a,b) (Finset.mem_antidiagonal.mpr rfl)]
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    congr 1
    apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
    rw [← he]
    have ha' : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb' : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · rintro ⟨i,j⟩ hij hne
    have heq : i + j = a + b := Finset.mem_antidiagonal.mp hij
    have hh : a < i ∨ b < j := by
      by_contra! hp
      exact hne (Prod.ext (show i = a by omega) (show j = b by omega))
    rcases hh with hi | hj
    · simp [above ha hi]
    · simp [above hb hj]

end DividedTransfer
end Langlands.Endoscopy.Packet
