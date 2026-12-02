import Langlands.Group.GL.UpperUnipotentPowers
import Langlands.Group.GL.Maps
import Langlands.Representation.Geometric.IntersectionLeviModulusBalance

/-!
# Upper unipotent matrices conjugated by a permutation matrix

For a permutation `w` and an upper unipotent matrix `u`, the conjugate `w⁻¹ u w` (with `w`
standing for its permutation matrix) has the diagonal entries of `u` in permuted order. Hence
if it is upper triangular it is upper unipotent, and then so is the conjugate of every `e`-th
root of `u` given by `upperUnipotentPowerRoot`. The module also records the balance of root
products behind the cancellation of moduli in the geometric lemma for the upper triangular
parabolic.
-/

open scoped BigOperators

namespace Langlands.GeneralLinear

universe u

variable {r : ℕ} {F : Type u} [Field F]

/-- The entries of `w⁻¹ g w` are the entries of `g` at the permuted indices. -/
theorem permutation_inv_conj_entry (w : Equiv.Perm (Fin r)) (g : GeneralLinear r F)
    (i j : Fin r) :
    ((permutation r F w)⁻¹ * g * permutation r F w) i j = g (w i) (w j) := by
  have h := permutation_conjugate_entry r F w⁻¹ g i j
  rw [permutation_inv, inv_inv, ← permutation_inv] at h
  exact h

/-- An upper triangular conjugate `w⁻¹ u w` of an upper unipotent matrix is upper unipotent. -/
theorem permutation_inv_conj_mem_upperUnipotent {w : Equiv.Perm (Fin r)} {u : GeneralLinear r F}
    (hu : u ∈ upperUnipotent r F)
    (hb : ((permutation r F w)⁻¹ * u * permutation r F w).val.IsUpperTriangular) :
    (permutation r F w)⁻¹ * u * permutation r F w ∈ upperUnipotent r F :=
  ⟨hb, fun i => by rw [permutation_inv_conj_entry]; exact hu.2 (w i)⟩

/-- If the conjugate `w⁻¹ u w` of an upper unipotent matrix is upper triangular, then so is the
conjugate of each root `upperUnipotentPowerRoot e u`, which is even upper unipotent. -/
theorem permutation_inv_conj_powerRoot_mem (e : ℕ) {w : Equiv.Perm (Fin r)}
    (u : upperUnipotent r F)
    (hb : ((permutation r F w)⁻¹ * u.val * permutation r F w).val.IsUpperTriangular) :
    (permutation r F w)⁻¹ * (upperUnipotentPowerRoot e u).val * permutation r F w ∈
      upperUnipotent r F := by
  let b : upperUnipotent r F :=
    ⟨_, permutation_inv_conj_mem_upperUnipotent u.property hb⟩
  have h : u.val * permutation r F w = permutation r F w * b.val := by
    change u.val * permutation r F w =
      permutation r F w * ((permutation r F w)⁻¹ * u.val * permutation r F w)
    group
  have hroot := upperUnipotentPowerRoot_mul_eq_mul e u b (permutation r F w) h
  have heq : (permutation r F w)⁻¹ * (upperUnipotentPowerRoot e u).val * permutation r F w =
      (upperUnipotentPowerRoot e b).val := by
    rw [mul_assoc, hroot, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [heq]
  exact (upperUnipotentPowerRoot e b).property

end Langlands.GeneralLinear

namespace Langlands.Geometric

/-- The balance of root products for a permutation `w`: the product of the quotients
`a i / a j` over `i < j`, times the same product for `a ∘ w`, is the square of the product over
the pairs `i < j` that `w⁻¹` keeps in order. -/
theorem prod_lt_mul_prod_lt_comp_eq_sq {r : ℕ} {A : Type*} [CommGroup A]
    (w : Equiv.Perm (Fin r)) (a : Fin r → A) :
    (∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2}, a ij.1.1 / a ij.1.2) *
        (∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2}, a (w ij.1.1) / a (w ij.1.2)) =
      (∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2 ∧ w⁻¹ ij.1 < w⁻¹ ij.2},
        a ij.1.1 / a ij.1.2) ^ 2 := by
  classical
  have hre : (∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2}, a (w ij.1.1) / a (w ij.1.2)) =
      ∏ ij : {ij : Fin r × Fin r // w⁻¹ ij.1 < w⁻¹ ij.2}, a ij.1.1 / a ij.1.2 := by
    have h := prod_pairs_reindex_iff w (fun ij : Fin r × Fin r => w⁻¹ ij.1 < w⁻¹ ij.2)
      (fun ij : Fin r × Fin r => ij.1 < ij.2)
      (fun ab => by simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]) (fun i => a (w i))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hbal := modulus_balance_root_products (fun i : Fin r => i) (fun i => w⁻¹ i) a
  have h3 : (∏ ij : {ij : Fin r × Fin r // ij.1 = ij.2 ∧ w⁻¹ ij.1 < w⁻¹ ij.2},
      a ij.1.1 / a ij.1.2) = 1 :=
    Finset.prod_eq_one fun ij _ => by rw [ij.2.1, div_self']
  have h4 : (∏ ij : {ij : Fin r × Fin r // w⁻¹ ij.1 = w⁻¹ ij.2 ∧ ij.1 < ij.2},
      a ij.1.1 / a ij.1.2) = 1 :=
    Finset.prod_eq_one fun ij _ => by rw [(w⁻¹).injective ij.2.1, div_self']
  have h5 : (∏ ij : {ij : Fin r × Fin r // w⁻¹ ij.1 < w⁻¹ ij.2 ∧ ij.1 ≤ ij.2},
      a ij.1.1 / a ij.1.2) =
      ∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2 ∧ w⁻¹ ij.1 < w⁻¹ ij.2}, a ij.1.1 / a ij.1.2 := by
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun ij => ?_) _ _ fun _ => rfl
    constructor
    · rintro ⟨hw, hle⟩
      refine ⟨lt_of_le_of_ne hle fun heq => ?_, hw⟩
      rw [heq] at hw
      exact lt_irrefl _ hw
    · rintro ⟨hlt, hw⟩
      exact ⟨hw, hlt.le⟩
  rw [hre]
  rw [h3, h4, h5, mul_one, one_mul] at hbal
  exact hbal

end Langlands.Geometric
