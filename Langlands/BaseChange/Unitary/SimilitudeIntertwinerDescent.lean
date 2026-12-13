import Mathlib.LinearAlgebra.TensorProduct.Basis
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta

/-! # Descent of simultaneous intertwiners over an infinite field -/

noncomputable section

open scoped TensorProduct
open Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {k L A : Type*} [Field k] [Infinite k] [Field L] [Algebra k L] [Ring A]

/-- A line containing a unit still contains one when the parameter is restricted
 to an infinite subfield. -/
theorem exists_subfield_unit_on_line (k : Type*) [Field k] [Infinite k] [Algebra k L]
    [Algebra L A] [FiniteDimensional L A] (x y : A) (c : L) (h : IsUnit (x + c • y)) :
    ∃ a : k, IsUnit (x + (algebraMap k L a) • y) := by
  obtain ⟨u, hu⟩ := h
  let r (a : k) := (c - algebraMap k L a)⁻¹
  have hr : Function.Injective r := fun a b hab =>
    (algebraMap k L).injective (sub_right_injective (inv_injective hab))
  let z := (↑u⁻¹ : A) * y
  obtain ⟨a, ha⟩ := (((finite_spectrum_of_finiteDimensional L z).insert 0).preimage hr.injOn).exists_notMem
  change r a ∉ insert (0 : L) (spectrum L z) at ha
  rw [Set.mem_insert_iff, not_or] at ha
  have hne : c - algebraMap k L a ≠ 0 := by simpa only [r, ne_eq, inv_eq_zero] using ha.1
  have h₁ := spectrum.notMem_iff.mp ha.2
  have h₂ := ((isUnit_iff_ne_zero.mpr hne).map (algebraMap L A)).mul h₁
  refine ⟨a, ?_⟩
  convert u.isUnit.mul h₂ using 1
  dsimp only [r, z]
  rw [mul_sub, ← map_mul, mul_inv_cancel₀ hne, map_one, ← Algebra.smul_def,
    mul_sub, mul_one, mul_smul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, hu, sub_smul]
  abel

variable [Algebra k A] [FiniteDimensional k A]

private theorem specialize_sum {ι : Type*} (p : Submodule k A) (b : ι → L) (v : ι → A)
    (hv : ∀ i, v i ∈ p) (s : Finset ι) (x : L ⊗[k] A)
    (h : IsUnit (x + ∑ i ∈ s, b i ⊗ₜ[k] v i)) :
    ∃ y ∈ p, IsUnit (x + (1 : L) ⊗ₜ[k] y) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨0, p.zero_mem, by simpa using h⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc] at h
    obtain ⟨y, hy, hu⟩ := ih _ h
    rw [add_right_comm, show b i ⊗ₜ[k] v i = b i • ((1 : L) ⊗ₜ[k] v i) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]] at hu
    obtain ⟨a, ha⟩ := exists_subfield_unit_on_line k _ _ _ hu
    refine ⟨y + a • v i, p.add_mem hy (p.smul_mem a (hv i)), ?_⟩
    rw [TensorProduct.tmul_add, ← add_assoc, TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul L a]
    exact ha

/-- The subspace of simultaneous intertwiners of two indexed families. -/
def simultaneousIntertwiners (k : Type*) [Field k] [Algebra k A] {ι : Type*} (x y : ι → A) :
    Submodule k A where
  carrier := {u | ∀ i, u * x i = y i * u}
  zero_mem' i := by rw [zero_mul, mul_zero]
  add_mem' {a b} ha hb i := by rw [add_mul, mul_add, ha i, hb i]
  smul_mem' r a ha i := by rw [smul_mul_assoc, mul_smul_comm, ha i]

/-- A geometric invertible intertwiner of arbitrary families descends to an
invertible intertwiner over the ground field. -/
theorem exists_simultaneous_intertwiner {ι : Type*} (x y : ι → A) (w : (L ⊗[k] A)ˣ)
    (hw : ∀ i, (w : L ⊗[k] A) * ((1 : L) ⊗ₜ[k] x i) = ((1 : L) ⊗ₜ[k] y i) * w) :
    ∃ u : Aˣ, ∀ i, (u : A) * x i = y i * u := by
  classical
  let b := Module.Free.chooseBasis k L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  let v := e (w : L ⊗[k] A)
  have hv (j) : v j ∈ simultaneousIntertwiners k x y := by
    intro i
    have H (z : L ⊗[k] A) : e (z * ((1 : L) ⊗ₜ[k] x i) - ((1 : L) ⊗ₜ[k] y i) * z) j =
        e z j * x i - y i * e z j := by
      induction z using TensorProduct.inductionOn with
      | tmul l a => simp only [e, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          map_sub, Finsupp.sub_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          smul_mul_assoc, mul_smul_comm]
      | add a b ha hb =>
        rw [add_mul, mul_add, add_sub_add_comm, map_add, Finsupp.add_apply, ha, hb,
          map_add, Finsupp.add_apply, add_mul, mul_add, add_sub_add_comm]
    exact sub_eq_zero.mp (by rw [show v = e (w : L ⊗[k] A) from rfl, ← H, hw i, sub_self,
      map_zero, Finsupp.zero_apply])
  have h : IsUnit (0 + ∑ i ∈ v.support, b i ⊗ₜ[k] v i) := by
    rw [zero_add]
    change IsUnit (v.sum fun i a => b i ⊗ₜ[k] a)
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    simpa only [v, e, LinearEquiv.symm_apply_apply] using w.isUnit
  obtain ⟨u, hu, hunit⟩ := specialize_sum _ b v hv _ _ h
  rw [zero_add] at hunit
  have hleft : Function.Injective (LinearMap.mulLeft k u) := by
    let t : A →ₐ[k] L ⊗[k] A := Algebra.TensorProduct.includeRight
    intro a b hab
    apply Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap k L).injective
    apply hunit.mul_left_cancel
    change t u * t a = t u * t b
    rw [← map_mul, ← map_mul, show u * a = u * b from hab]
  have hu' : IsUnit u := (Algebra.lmul_isUnit_iff (R := k)).mp <|
    (Module.End.isUnit_iff _).mpr ⟨hleft, LinearMap.surjective_of_injective hleft⟩
  obtain ⟨a, rfl⟩ := hu'
  exact ⟨a, hu⟩

end Langlands.BaseChange.Unitary
