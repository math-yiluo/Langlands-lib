import Langlands.Endoscopy.Parameter.ArthurWeights

/-! # Extremal columns of an Arthur block -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL
open Matrix
universe u
variable {m n : ℕ+}

/-- Embed the first representation at the monomial with second exponent `r`. -/
def arthurColumn (r : Fin n) : (Fin m → ℂ) →ₗ[ℂ] (Fin (m.val * n.val) → ℂ) :=
  (tensorSlices m n).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : Fin n => Fin m → ℂ) r)

theorem column_apply (r : Fin n) (x : Fin m → ℂ) (i : Fin m) (s : Fin n) :
    arthurColumn r x (finProdFinEquiv (i,s)) = if s = r then x i else 0 := by
  change (Pi.single r x : Fin n → Fin m → ℂ) (finProdFinEquiv.symm (finProdFinEquiv (i,s))).2
    (finProdFinEquiv.symm (finProdFinEquiv (i,s))).1 = _
  simp [Pi.single_apply, ite_apply]

theorem column_injective (r : Fin n) : Function.Injective (arthurColumn (m := m) r) := by
  intro x y h
  funext i
  simpa only [column_apply, ite_true] using congrFun h (finProdFinEquiv (i,r))

theorem sum_column (x : Fin (m.val * n.val) → ℂ) :
    (∑ r : Fin n, arthurColumn r (tensorSlices m n x r)) = x := by
  funext k
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [Finset.sum_apply, column_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- A torus element separating the weights in every symmetric power. -/
def arthurTorus : SL₂ := Matrix.SpecialLinearGroup.diag2 2 (by norm_num)

/-- The determinant-one Weyl representative sending the first basis vector to the second. -/
def arthurWeyl : SL₂ := ⟨!![0,-1;1,0], by simp [Matrix.det_fin_two]⟩

open Polynomial in
theorem arthurEntry_torus (n : ℕ+) (r s : Fin n) :
    arthurEntry n arthurTorus r s =
      if r = s then (2 : ℂ) ^ (n.val - 1 - s.val) / 2 ^ s.val else 0 := by
  have h00 : arthurTorus.val 0 0 = 2 := rfl
  have h01 : arthurTorus.val 0 1 = 0 := rfl
  have h10 : arthurTorus.val 1 0 = 0 := rfl
  have h11 : arthurTorus.val 1 1 = 2⁻¹ := rfl
  rw [arthurEntry, h00, h01, h10, h11, map_zero, zero_mul, add_zero, zero_add, mul_pow,
    ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, inv_pow, div_eq_mul_inv]
  simp only [Fin.val_inj]

open Polynomial in
theorem arthurEntry_weyl (n : ℕ+) (r s : Fin n) :
    arthurEntry n arthurWeyl r s = if r = s.rev then (-1 : ℂ) ^ s.val else 0 := by
  have h00 : arthurWeyl.val 0 0 = 0 := rfl
  have h01 : arthurWeyl.val 0 1 = -1 := rfl
  have h10 : arthurWeyl.val 1 0 = 1 := rfl
  have h11 : arthurWeyl.val 1 1 = 0 := rfl
  rw [arthurEntry, h00, h01, h10, h11, map_zero, map_one, zero_mul, one_mul, zero_add,
    add_zero, ← map_pow, mul_comm, coeff_C_mul_X_pow]
  simp only [← Fin.val_inj (a := r) (b := s.rev), Fin.val_rev, Nat.sub_sub, add_comm 1]

namespace TensorFormula
variable {G : Type u} [Group G] [TopologicalSpace G] {k : LocalKind}
    {φ : LRep k G m} {ψ : AHom k G (m.val * n.val)} (h : TensorFormula m n φ ψ)
include h

theorem act_column (t : LSource k G) (a : SL₂) (r s : Fin n) (c : ℂ)
    (ha : ∀ j, arthurEntry n a j r = if j = s then c else 0) (x : Fin m → ℂ) :
    (ψ (t,a)).val *ᵥ arthurColumn r x = c • arthurColumn s ((φ.val t).val *ᵥ x) := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Pi.smul_apply, column_apply]
  by_cases hj : j = s <;> simp [h t a, ha, column_apply, hj, mulVec, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm]

theorem act_first (t : LSource k G) (r : Fin n) (x : Fin m → ℂ) :
    (ψ (t,1)).val *ᵥ arthurColumn r x = arthurColumn r ((φ.val t).val *ᵥ x) := by
  rw [h.act_column t 1 r r 1, one_smul]
  intro j
  have h00 : (1 : SL₂).val 0 0 = 1 := rfl
  have h01 : (1 : SL₂).val 0 1 = 0 := rfl
  have h10 : (1 : SL₂).val 1 0 = 0 := rfl
  have h11 : (1 : SL₂).val 1 1 = 1 := rfl
  simp [arthurEntry, h00, h01, h10, h11, Polynomial.coeff_X_pow, Fin.val_inj, eq_comm]

theorem act_torus (r : Fin n) (x : Fin m → ℂ) :
    (ψ (1,arthurTorus)).val *ᵥ arthurColumn r x =
      ((2 : ℂ) ^ (n.val - 1 - r.val) / 2 ^ r.val) • arthurColumn r x := by
  rw [h.act_column 1 arthurTorus r r _ (fun j => arthurEntry_torus n j r), map_one,
    Units.val_one, one_mulVec]

theorem act_weyl (r : Fin n) (x : Fin m → ℂ) :
    (ψ (1,arthurWeyl)).val *ᵥ arthurColumn r x = (-1 : ℂ) ^ r.val • arthurColumn r.rev x := by
  rw [h.act_column 1 arthurWeyl r r.rev _ (fun j => arthurEntry_weyl n j r), map_one,
    Units.val_one, one_mulVec]

end TensorFormula
end Langlands.Endoscopy.Parameter.GlobalGL
