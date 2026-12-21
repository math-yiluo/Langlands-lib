import Mathlib.Algebra.Colimit.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Localization of a complex vector space at one operator -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean
universe w t r
variable {V : Type w} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
  {W : Type t} [AddCommGroup W] [Module ℂ W]
  {E : Type r} [AddCommGroup E] [Module ℂ E]

namespace VectorLocalization

def transition (i j : ℕ) (_ : i ≤ j) : V →ₗ[ℂ] V := T ^ (j-i)

instance : DirectedSystem (fun _ : ℕ => V) (transition T · · ·) where
  map_self i x := by simp [transition]
  map_map k j i hij hjk x := by
    unfold transition
    rw [← Module.End.mul_apply,← pow_add,show k-j+(j-i) = k-i by omega]

end VectorLocalization

/-- Fractions with denominators the nonnegative powers of `T`. -/
abbrev VectorLocalization :=
  Module.DirectLimit (fun _ : ℕ => V) (VectorLocalization.transition T)

namespace VectorLocalization

def frac (n : ℕ) : V →ₗ[ℂ] VectorLocalization T :=
  Module.DirectLimit.of ℂ ℕ (fun _ : ℕ => V) (transition T) n

theorem frac_succ (n : ℕ) (x : V) : frac T (n+1) (T x) = frac T n x := by
  have h := Module.DirectLimit.of_f (G := fun _ : ℕ => V) (f := transition T)
    (hij := Nat.le_succ n) (x := x)
  simpa only [frac,transition,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,pow_one] using h

theorem exists_frac (y : VectorLocalization T) : ∃ n x, frac T n x = y :=
  Module.DirectLimit.exists_of y

theorem frac_eq_zero {n : ℕ} {x : V} (h : frac T n x = 0) : ∃ m : ℕ, (T ^ m) x = 0 := by
  obtain ⟨j,hj,hz⟩ := Module.DirectLimit.of.zero_exact (G := fun _ : ℕ => V)
    (f := transition T) (i := n) (x := x) h
  exact ⟨j-n,hz⟩

theorem frac_injective (hi : Function.Injective T) (n : ℕ) : Function.Injective (frac T n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨m,hm⟩ := frac_eq_zero T hx
  rw [Module.End.pow_apply] at hm
  exact hi.iterate m (hm.trans (show T^[m] 0 = 0 by rw [← Module.End.pow_apply,map_zero]).symm)

variable (g : ℕ → V →ₗ[ℂ] E) (hg : ∀ n x, g (n+1) (T x) = g n x)

def descend : VectorLocalization T →ₗ[ℂ] E :=
  Module.DirectLimit.lift ℂ ℕ (fun _ : ℕ => V) (transition T) g (by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => simp [transition]
    | succ j hj ih =>
      unfold transition at *
      rw [show j+1-i = (j-i)+1 by omega,pow_succ',Module.End.mul_apply,hg,ih])

@[simp] theorem descend_frac (n : ℕ) (x : V) : descend T g hg (frac T n x) = g n x :=
  Module.DirectLimit.lift_of _ _ _

def shift : Module.End ℂ (VectorLocalization T) :=
  descend T (fun n => frac T (n+1)) (fun n => frac_succ T (n+1))

def op : Module.End ℂ (VectorLocalization T) :=
  descend T (fun n => (frac T n).comp T) (fun n x => frac_succ T n (T x))

@[simp] theorem shift_frac (n : ℕ) (x : V) : shift T (frac T n x) = frac T (n+1) x :=
  descend_frac T _ _ n x

@[simp] theorem op_frac (n : ℕ) (x : V) : op T (frac T n x) = frac T n (T x) :=
  descend_frac T (fun n => (frac T n).comp T) _ n x

@[simp] theorem op_shift (y : VectorLocalization T) : op T (shift T y) = y := by
  obtain ⟨n,x,rfl⟩ := exists_frac T y
  rw [shift_frac,op_frac,frac_succ]

@[simp] theorem shift_op (y : VectorLocalization T) : shift T (op T y) = y := by
  obtain ⟨n,x,rfl⟩ := exists_frac T y
  rw [op_frac,shift_frac,frac_succ]

theorem op_bijective : Function.Bijective (op T) :=
  ⟨Function.LeftInverse.injective (shift_op T), Function.RightInverse.surjective (op_shift T)⟩

variable (S : Module.End ℂ W) (i : V →ₗ[ℂ] W) (hi : ∀ x, i (T x) = S (i x))

def map : VectorLocalization T →ₗ[ℂ] VectorLocalization S :=
  descend T (fun n => (frac S n).comp i) (by
    intro n x
    rw [LinearMap.comp_apply,hi,frac_succ,LinearMap.comp_apply])

@[simp] theorem map_frac (n : ℕ) (x : V) : map T S i hi (frac T n x) = frac S n (i x) :=
  descend_frac T (fun n => (frac S n).comp i) _ n x

theorem map_injective (hinj : Function.Injective i) : Function.Injective (map T S i hi) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨n,x,rfl⟩ := exists_frac T y
  rw [map_frac] at hy
  obtain ⟨m,hm⟩ := frac_eq_zero S hy
  have hpow : i ((T ^ m) x) = (S ^ m) (i x) := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hi,ih]
  have hz := hinj (hpow.trans (hm.trans (map_zero i).symm))
  have h := Module.DirectLimit.of_f (G := fun _ : ℕ => V) (f := transition T)
    (hij := Nat.le_add_right n m) (x := x)
  change frac T (n+m) ((T ^ (n+m-n)) x) = frac T n x at h
  rw [← h,Nat.add_sub_cancel_left,hz,map_zero]

end VectorLocalization
end Langlands.Archimedean
