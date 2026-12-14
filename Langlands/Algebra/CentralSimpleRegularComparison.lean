import Langlands.Algebra.CentralSimpleCommutingActions
import Langlands.Algebra.SemisimpleCyclicComparison
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # The regular bimodule as a cyclic model -/

noncomputable section

namespace Langlands.CentralSimple

open scoped TensorProduct
open CyclicComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {K F A : Type*} [Field K] [Field F] [Ring A] [Algebra K F] [Algebra K A]
    [Algebra ℚ F] [Algebra ℚ A] (i : F →ₐ[K] A) (L : Type*) [Field L] [Algebra ℚ L]
local notation "V" => L ⊗[ℚ] A
local notation "R" => L ⊗[ℚ] (F ⊗[K] A)

private def rightAction : F →+* Module.End ℚ A where
  toFun b := LinearMap.mulRight ℚ (i b)
  map_add' a b := by ext x; change x * i (a + b) = x * i a + x * i b; rw [map_add, mul_add]
  map_mul' a b := by
    ext x
    change x * i (a * b) = x * i b * i a
    rw [mul_comm a b, map_mul, mul_assoc]
  map_zero' := by ext x; change x * i 0 = 0; rw [map_zero, mul_zero]
  map_one' := by ext x; change x * i 1 = x; rw [map_one, mul_one]

private def rationalAction : F ⊗[K] A →ₐ[ℚ] Module.End ℚ A :=
  jointAction (K := K) (rightAction i) (Algebra.lmul ℚ A).toRingHom
    (fun b a => (LinearMap.commute_mulLeft_right a (i b)).symm)
    (fun c => LinearMap.ext fun x => show x * i (algebraMap K F c) = algebraMap K A c * x by
      rw [i.commutes, Algebra.commutes])

/-- The extension of the two-sided action on the algebra itself. -/
def regularAction : R →ₐ[L] Module.End L V :=
  AlgHom.liftEquiv ℚ L _ _ ((Module.End.baseChangeHom ℚ L A).comp (rationalAction i))

theorem regularAction_tmul (b : F) (a : A) (x : V) :
    regularAction i L (1 ⊗ₜ[ℚ] (b ⊗ₜ[K] a)) x = (1 ⊗ₜ[ℚ] a) * x * (1 ⊗ₜ[ℚ] i b) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  | tmul z x =>
    rw [regularAction, AlgHom.liftEquiv_tmul, one_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl

private theorem left_formula (a : A) (x : V) :
    regularAction i L (1 ⊗ₜ[ℚ] ((1 : F) ⊗ₜ[K] a)) x = (1 ⊗ₜ[ℚ] a) * x := by
  rw [regularAction_tmul, map_one, ← Algebra.TensorProduct.one_def, mul_one]

private theorem end_formula (f : Module.End L V)
    (hf : ∀ a x, f (regularAction i L a x) = regularAction i L a (f x)) :
    (∀ x, f x = x * f 1) ∧ (∀ b, Commute (f 1) (1 ⊗ₜ[ℚ] i b)) := by
  have he (x : V) : f x = x * f 1 := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, add_mul]
    | tmul z a =>
      have h := hf (1 ⊗ₜ[ℚ] ((1 : F) ⊗ₜ[K] a)) 1
      rw [left_formula, left_formula, mul_one] at h
      rw [show z ⊗ₜ[ℚ] a = z • ((1 : L) ⊗ₜ[ℚ] a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, h, smul_mul_assoc]
  refine ⟨he, fun b => ?_⟩
  have h := hf (1 ⊗ₜ[ℚ] (b ⊗ₜ[K] (1 : A))) 1
  rw [regularAction_tmul, regularAction_tmul, ← Algebra.TensorProduct.one_def,
    one_mul, one_mul, one_mul, he] at h
  exact h.symm

/-- If the centralizer of the field action after scalar extension is
commutative, the regular bimodule has commutative endomorphism ring. -/
def regularModel (hc : ∀ x y : V, (∀ b, Commute x (1 ⊗ₜ[ℚ] i b)) →
    (∀ b, Commute y (1 ⊗ₜ[ℚ] i b)) → Commute x y) : CyclicModel (regularAction i L) where
  vector := 1
  cyclic x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by rw [map_add, LinearMap.add_apply, hr, hs]⟩
    | tmul z a =>
      refine ⟨z • ((1 : L) ⊗ₜ[ℚ] ((1 : F) ⊗ₜ[K] a)), ?_⟩
      rw [map_smul, LinearMap.smul_apply, left_formula, mul_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  commutative f g hf hg x := by
    obtain ⟨ef, cf⟩ := end_formula i L f hf
    obtain ⟨eg, cg⟩ := end_formula i L g hg
    rw [ef (g x), eg (f x), eg x, ef x, mul_assoc, mul_assoc, (hc _ _ cg cf).eq]

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ A]

/-- A faithful action in the dimension of the regular bimodule admits a
frame respecting both factors. -/
theorem exists_regular_frame {Y : Type*} [AddCommGroup Y] [Module L Y] [FiniteDimensional L Y]
    (hc : ∀ x y : V, (∀ b, Commute x (1 ⊗ₜ[ℚ] i b)) →
      (∀ b, Commute y (1 ⊗ₜ[ℚ] i b)) → Commute x y)
    (τ : R →ₐ[L] Module.End L Y) (hτ : Function.Injective τ)
    (hdim : Module.finrank ℚ A = Module.finrank L Y) :
    ∃ e : V ≃ₗ[L] Y, ∀ b a x,
      e ((1 ⊗ₜ[ℚ] a) * x * (1 ⊗ₜ[ℚ] i b)) = τ (1 ⊗ₜ[ℚ] (b ⊗ₜ[K] a)) (e x) := by
  have : IsSemisimpleRing R := joint_semisimple L
  have hd : Module.finrank L V = Module.finrank L Y := by
    rw [Module.finrank_baseChange, hdim]
  obtain ⟨e, he⟩ := (regularModel i L hc).exists_equiv τ hd (fun a h => by
    rw [hτ (h.trans (map_zero τ).symm), map_zero])
  exact ⟨e, fun b a x => by rw [← regularAction_tmul, he]⟩

end Langlands.CentralSimple
