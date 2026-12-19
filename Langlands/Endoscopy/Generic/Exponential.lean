import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # Separating the exponential and polynomial coordinates -/
noncomputable section
namespace Langlands.Endoscopy.Generic.Jordan
open Polynomial

abbrev Family := ℕ → ℂ → ℂ

def atom (a : ℂ) : ℂ[X] →ₗ[ℂ] Family where
  toFun p n t := a ^ n * p.eval t
  map_add' p q := by ext n t : 2; simp [mul_add]
  map_smul' c p := by ext n t : 2; simp [Polynomial.smul_eq_C_mul, mul_left_comm]

def functions : Submodule ℂ Family := ⨆ a, LinearMap.range (atom a)

theorem atom_mem (a : ℂ) (p : ℂ[X]) : (fun n t => a ^ n * p.eval t) ∈ functions :=
  Submodule.mem_iSup_of_mem a ⟨p, rfl⟩

theorem poly_mem (p : ℂ[X]) : (fun _ : ℕ => fun t => p.eval t) ∈ functions := by
  simpa using atom_mem 1 p

theorem const_mem (c : ℂ) : (fun _ : ℕ => fun _ : ℂ => c) ∈ functions := by
  simpa using poly_mem (C c)

theorem mul_mem {f g : Family} (hf : f ∈ functions) (hg : g ∈ functions) :
    f * g ∈ functions := by
  refine Submodule.iSup_induction _ (motive := fun u => u * g ∈ functions) hf ?_
    (by simp) (fun x y hx hy => by rw [add_mul]; exact functions.add_mem hx hy)
  rintro a _ ⟨p, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun u => atom a p * u ∈ functions) hg ?_
    (by simp) (fun x y hx hy => by rw [mul_add]; exact functions.add_mem hx hy)
  rintro b _ ⟨q, rfl⟩
  have he : atom a p * atom b q = atom (a * b) (p * q) := by
    ext n t : 2
    simp [atom, mul_pow]
    ring
  rw [he]
  exact atom_mem _ _

private def shift : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem diff (a : ℂ) (p : ℂ[X]) (d n : ℕ) :
    ((shift - a • 1) ^ d) (fun m => a ^ m * p.eval (m : ℂ)) n =
    a ^ (n + d) * ((fwdDiff (1 : ℂ))^[d] p.eval) n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change ((shift - a • 1) ^ d) _ (n+1) - _ = _
    rw [ih, ih, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
      show n + 1 + d = n + d + 1 by omega, ← Nat.add_assoc, pow_succ]
    unfold fwdDiff
    ring

private theorem diagonal_mem (a : ℂ) {f : Family} (hf : f ∈ LinearMap.range (atom a)) :
    (fun n : ℕ => f n n) ∈ shift.maxGenEigenspace a := by
  obtain ⟨p, rfl⟩ := hf
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨p.natDegree + 1, ?_⟩
  ext n : 1
  change ((shift - a • 1) ^ (p.natDegree + 1)) (fun m => a ^ m * p.eval (m : ℂ)) n = 0
  rw [diff, Polynomial.fwdDiff_iter_degree_add_one_eq_zero, Pi.zero_apply, mul_zero]

theorem at_one {f : Family} (hf : f ∈ functions) (hz : ∀ n : ℕ, f n n = 0) (t : ℂ) :
    f 1 t = 0 := by
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hf
  have hdiag : ∑ a ∈ v.support, (fun n : ℕ => v a n n) = 0 := by
    ext n : 1
    simpa [Finsupp.sum, Finset.sum_apply] using hz n
  have he := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    shift.independent_maxGenEigenspace _ _ (fun a _ => diagonal_mem a (hv a)) hdiag
  simp only [Finsupp.sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hh := he a ha
  obtain ⟨p,hp⟩ := hv a
  rw [← hp] at hh ⊢
  change a ^ 1 * p.eval t = 0
  by_cases h : a = 0
  · simp [h]
  have hp₀ : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n, rfl⟩
    exact (mul_eq_zero.mp (show a ^ n * p.eval (n : ℂ) = 0 from congrFun hh n)).resolve_left
      (pow_ne_zero _ h)
  simp [hp₀]

end Langlands.Endoscopy.Generic.Jordan
