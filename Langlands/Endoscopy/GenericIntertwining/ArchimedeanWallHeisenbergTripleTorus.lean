import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergTriple
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergDiagonal

/-! # The torus on a signed unitary triple -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple

open Langlands.RealReductive Langlands.GroupScheme.SU3Root SU21
open ClassicalTits ClassicalForm ClassicalAdjoint
open scoped _root_.Matrix ComplexConjugate
open ComplexKernel (SU)

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} (T : Triple n)

theorem compact (k : SU) : T.hom (compactBlock k) ∈ (unitaryReal n).maximalCompact := by
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
  exact T.compact_unitary k

theorem push_row_off (A : Mat 3) (k l : Fin n) (hk : ∀ a, k ≠ T.slot a) :
    T.corner.push A k l = 0 := by
  simp [Corner.push_apply, corner, Matrix.mul_apply, columns, hk]

theorem push_col_off (A : Mat 3) (k l : Fin n) (hl : ∀ b, l ≠ T.slot b) :
    T.corner.push A k l = 0 := by
  simp [Corner.push_apply, corner, Matrix.mul_apply, columns, hl]

theorem push_entry (A : Mat 3) (a b : Fin 3) :
    T.corner.push A (T.slot a) (T.slot b) = T.coeff a * A a b * T.coeff b := by
  rw [Corner.push_apply, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [corner, columns, T.star_coeff]
    · intro c _ hc; simp [corner, columns, T.slot_injective.eq_iff, hc.symm]
    · simp
  · intro c _ hc; simp [corner, columns, T.slot_injective.eq_iff, hc.symm]
  · simp

private theorem extend_diagonal (d : Fin n → ℂ) (v : Fin 3 → ℂ)
    (h : ∀ a, d (T.slot a) = v a) (h' : ∀ k, (∀ a, k ≠ T.slot a) → d k = 1) :
    T.corner.extend (Matrix.diagonal v) = Matrix.diagonal d := by
  ext k l
  rw [Corner.extend, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hk : ∃ a, k = T.slot a
  · obtain ⟨a,rfl⟩ := hk
    by_cases hl : ∃ b, l = T.slot b
    · obtain ⟨b,rfl⟩ := hl
      rw [push_entry, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst b
        simp only [ite_true, h]
        rw [mul_right_comm, coeff_sq, one_mul, add_comm, sub_add_cancel]
      · simp [T.slot_injective.eq_iff, hab]
    · simp only [T.push_col_off _ _ _ (not_exists.mp hl), Ne.symm (not_exists.mp hl a),
        ite_false, add_zero]
  · rw [T.push_row_off _ _ _ (not_exists.mp hk), h' k (not_exists.mp hk), add_zero]

/-- Entries of the rank-one diagonal after extension to the ambient unitary group. -/
def torusValue (z : ℂˣ) (k : Fin n) : ℂ :=
  if k = T.i then z.val else if k = T.j then conj z.val * z.val⁻¹
  else if k = T.i.rev then (conj z.val)⁻¹ else 1

theorem hom_m (z : ℂˣ) : (T.hom (SU21.m ℝ ℂ z)).val.val = Matrix.diagonal (T.torusValue z) := by
  rw [hom_val]
  let v := fun a => (diagonalEntries (fieldInvolution ℝ ℂ) z a : ℂ)
  have he : (SU21.m ℝ ℂ z).val.val = Matrix.diagonal v := by
    ext a b
    change diagonal (fieldInvolution ℝ ℂ) z a b = _
    simp [diagonal_apply, Matrix.diagonal_apply, v]
  rw [he]
  apply T.extend_diagonal
  · intro a
    fin_cases a <;> simp [slot, torusValue, v, diagonalEntries, T.ne.symm,
      T.ne_rev.symm, T.rev_ne, real_conjugation, Units.val_inv_eq_inv_val]
  · intro k hk
    simp [torusValue, show k ≠ T.i from hk 0, show k ≠ T.j from hk 1,
      show k ≠ T.i.rev from hk 2]

theorem hom_compact (z : ℂˣ) (hz : ‖z.val‖ = 1) : (T.hom (SU21.m ℝ ℂ z)).val.val =
    compactCoordinate T.i z * compactCoordinate T.j z⁻¹ := by
  have hc : conj z.val = z.val⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [hom_m, compactCoordinate_eq, compactCoordinate_eq]
  change _ = Matrix.diagonal (fun k : Fin n => (orbitValue T.i z k : ℂ)) *
    Matrix.diagonal (fun k : Fin n => (orbitValue T.j z⁻¹ k : ℂ))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hi : k = T.i
  · subst k
    simp [torusValue, orbitValue, axis_apply, T.fixed, T.ne, T.ne_rev]
  by_cases hj : k = T.j
  · subst k
    simp [torusValue, orbitValue, axis_apply, T.fixed, T.ne.symm, T.rev_ne.symm, hc,
      Units.val_inv_eq_inv_val, sq]
  by_cases hr : k = T.i.rev
  · subst k
    simp [torusValue, orbitValue, axis_apply, T.fixed, hi, hj, hc]
  simp [torusValue, orbitValue, axis_apply, T.fixed, hi, hj, hr]

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

theorem hom_split (t : ℝ) : (T.hom (splitMatrix t)).val.val =
    NormedSpace.exp (t • ArchimedeanClassical.splitMatrix .linear ℂ (axis T.i - axis T.i.rev)) := by
  let z := Units.mk0 (Real.exp t : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
  let x := axis T.i - axis T.i.rev
  let X := Matrix.diagonal (fun k : Fin n => algebraMap ℝ ℂ (exponent .linear x k : ℝ))
  change _ = NormedSpace.exp (t • X)
  have h : t • X =
      Matrix.diagonal (fun k : Fin n => algebraMap ℝ ℂ (t * ((axis T.i - axis T.i.rev) k : ℝ))) := by
    ext k l
    by_cases e : k = l <;> simp [X, x, e,
      ArchimedeanClassical.linear_exponent, Complex.real_smul]
  rw [splitMatrix, hom_m, h, Matrix.exp_diagonal]
  congr 1
  funext k
  change T.torusValue z k = _
  rw [Pi.coe_exp, ← NormedSpace.map_exp (algebraMap ℝ ℂ) (continuous_algebraMap ℝ ℂ),
    ← Real.exp_eq_exp_ℝ]
  by_cases hi : k = T.i
  · subst k; simp [torusValue, z, axis_apply, T.ne_rev]
  by_cases hr : k = T.i.rev
  · subst k; simp [torusValue, z, axis_apply, hi, T.rev_ne, Real.exp_neg, ← Complex.exp_conj]
  simp [torusValue, z, axis_apply, hi, hr, ← Complex.exp_conj, Complex.exp_ne_zero]

theorem split_part {P : ParabolicPair (unitaryReal n)} {J : P.splitPart}
    (hJ : (J : Mat n) = ArchimedeanClassical.splitMatrix .linear ℂ (axis T.i - axis T.i.rev))
    (t : ℝ) : T.hom (splitMatrix t) = P.splitPartExp (t • J) := by
  apply (unitaryReal n).toUnits_injective
  apply Units.ext
  rw [ParabolicPair.coe_splitPartExp, RealReductiveGroup.coe_toUnits_exp]
  change (T.hom (splitMatrix t)).val.val = NormedSpace.exp (t • (J : Mat n))
  rw [hJ]
  exact T.hom_split t

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg.Triple
