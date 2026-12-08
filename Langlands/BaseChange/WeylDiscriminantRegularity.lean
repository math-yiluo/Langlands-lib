import Langlands.Automorphic.AssociatedGammaTriangular
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Mathlib.Order.Prod.Lex.Basic

/-! # The matrix Weyl discriminant detects repeated complex eigenvalues -/

noncomputable section

open Polynomial
open scoped BigOperators Matrix
open Langlands.GeneralLinear

set_option autoImplicit false

namespace Langlands.BaseChange

variable {F : Type*} [Field F] {n : ℕ}

private theorem isUpperTriangular_unitInv (g : GeneralLinear n F)
    (hg : g.val.IsUpperTriangular) : (g⁻¹).val.IsUpperTriangular := by
  let := g.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hg

private theorem adjointCharpoly_of_upperTriangular (g : GeneralLinear n F)
    (hg : g.val.IsUpperTriangular) :
    (linearAdjoint g - LinearMap.id).charpoly =
      ∏ p : Fin n × Fin n, (X - C (g.val p.1 p.1 * (g⁻¹).val p.2 p.2 - 1)) := by
  classical
  have hgInv := isUpperTriangular_unitInv g hg
  let e : (Fin n × Fin n) ≃ (Fin n ×ₗ (Fin n)ᵒᵈ) :=
    (Equiv.prodCongr (Equiv.refl _) OrderDual.toDual).trans toLex
  let b := Matrix.stdBasis F (Fin n) (Fin n)
  let A := LinearMap.toMatrix b b (linearAdjoint g - LinearMap.id)
  let T := Matrix.reindex e e A
  have hT : T.IsUpperTriangular := by
    intro p q hpq
    have hne : e.symm p ≠ e.symm q := fun h => hpq.ne (e.symm.injective h).symm
    have hlt : (e.symm q).1 < (e.symm p).1 ∨
        (e.symm q).1 = (e.symm p).1 ∧ (e.symm p).2 < (e.symm q).2 :=
      Prod.Lex.lt_iff.mp hpq
    change A (e.symm p) (e.symm q) = 0
    dsimp only [A, b]
    rw [toMatrix_linearAdjoint_sub_one_apply, ite_eq_right hne, sub_zero]
    rcases hlt with h | ⟨_, h⟩
    · rw [hg h, zero_mul]
    · rw [hgInv h, mul_zero]
  calc
    _ = T.charpoly := by
      rw [Matrix.charpoly_reindex, LinearMap.charpoly_toMatrix]
    _ = ∏ p : Fin n × Fin n, (X - C (g.val p.1 p.1 * (g⁻¹).val p.2 p.2 - 1)) := by
      rw [Matrix.charpoly_of_isUpperTriangular T hT]
      apply Finset.prod_equiv e.symm (by simp)
      intro p _
      change X - C (A (e.symm p) (e.symm p)) = _
      dsimp only [A, b]
      rw [toMatrix_linearAdjoint_sub_one_apply, ite_eq_left rfl]

private def triangularDiagonalUnit (g : GeneralLinear n F) (hg : g.val.IsUpperTriangular)
    (i : Fin n) : Fˣ := by
  have hgInv := isUpperTriangular_unitInv g hg
  have hmul : g.val i i * (g⁻¹).val i i = 1 := by
    have hsum : (g.val * (g⁻¹).val) i i = g.val i i * (g⁻¹).val i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · rw [hg hj, zero_mul]
        · rw [hgInv hj, mul_zero]
      · simp
    rw [← hsum, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  exact ⟨g.val i i, (g⁻¹).val i i, hmul, by rw [mul_comm]; exact hmul⟩

private theorem weylDiscriminant_eq_diagonal_of_upperTriangular (g : GeneralLinear n F)
    (hg : g.val.IsUpperTriangular) :
    weylDiscriminant g = weylDiscriminant (Iwasawa.diagonalUnits (triangularDiagonalUnit g hg)) := by
  classical
  let d := triangularDiagonalUnit g hg
  have hd : (Iwasawa.diagonalUnits d).val.IsUpperTriangular := by
    intro i j hj
    rw [Iwasawa.diagonalUnits_val]
    exact Matrix.diagonal_apply_ne _ (show i ≠ j from hj.ne')
  rw [weylDiscriminant, weylDiscriminant, adjointCharpoly_of_upperTriangular g hg,
    adjointCharpoly_of_upperTriangular _ hd]
  apply congrArg (fun p : F[X] => p.coeff n)
  apply Finset.prod_congr rfl
  intro p _
  rw [← map_inv, Iwasawa.diagonalUnits_val, Iwasawa.diagonalUnits_val,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  rfl

/-- For an invertible complex matrix, the Weyl discriminant is nonzero exactly when
all roots of its characteristic polynomial are simple. -/
def ComplexWeylDiscriminantRegularityStatement : Prop :=
  ∀ (n : ℕ) (g : GeneralLinear n ℂ), weylDiscriminant g ≠ 0 ↔ g.val.charpoly.roots.Nodup

theorem complexWeylDiscriminantRegularity : ComplexWeylDiscriminantRegularityStatement := by
  classical
  intro n g
  let ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp (zpowersHom (GeneralLinear n ℂ) g)
  obtain ⟨P, Q, hPQ, htri⟩ := LieKolchin.exists_triangularizing_cyclic n ρ
  let k : GeneralLinear n ℂ := ⟨Q, P, mul_eq_one_comm.mp hPQ, hPQ⟩
  let t := k * g * k⁻¹
  have ht : t.val.IsUpperTriangular := by
    intro i j hj
    have hρ : ρ (Multiplicative.ofAdd 1) = g.val := by simp [ρ]
    have h := htri (Multiplicative.ofAdd 1) i j hj
    rw [hρ] at h
    exact h
  have hconj : t.val.charpoly = g.val.charpoly := by
    change (k.val * g.val * k.inv).charpoly = _
    rw [Units.inv_eq_val_inv, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  let d := triangularDiagonalUnit t ht
  have hchar : t.val.charpoly = (Matrix.diagonal fun i => (d i : ℂ)).charpoly := by
    rw [Matrix.charpoly_of_isUpperTriangular _ ht, Matrix.charpoly_diagonal]
    rfl
  have hroots : (Matrix.diagonal fun i => (d i : ℂ)).charpoly.roots =
      (List.ofFn (fun i => (d i : ℂ)) : Multiset ℂ) := by
    rw [Matrix.charpoly_diagonal,
      ← Polynomial.roots_multiset_prod_X_sub_C (List.ofFn (fun i => (d i : ℂ)) : Multiset ℂ),
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [← weylDiscriminant_conj k g, ← hconj, hchar, hroots, Multiset.coe_nodup, List.nodup_ofFn]
  change weylDiscriminant t ≠ 0 ↔ Function.Injective (fun i => (d i : ℂ))
  rw [weylDiscriminant_eq_diagonal_of_upperTriangular t ht, weylDiscriminant_diagonalUnits]
  constructor
  · intro hn i j hij
    change (d i : ℂ) = (d j : ℂ) at hij
    by_contra hne
    apply hn
    apply Finset.prod_eq_zero (i := (i, j)) (by simp [hne])
    change 1 - (d i : ℂ) / (d j : ℂ) = 0
    rw [hij, div_self (d j).ne_zero, sub_self]
  · intro hinj
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp hzero
    have hdiv := (sub_eq_zero.mp hzero).symm
    have he := (div_eq_iff (d p.2).ne_zero).mp hdiv
    exact (Finset.mem_offDiag.mp hp).2.2 (hinj (by simpa using he))

end Langlands.BaseChange
