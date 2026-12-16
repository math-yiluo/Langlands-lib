import Langlands.Covering.KazhdanPatterson.KPCompactCharacterTrace
import Langlands.Representation.AffineGeneric.TestFunction

/-! # Cyclic rotation of affine generic characters -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric LevelZero GeneralLinear ValuativeRel
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)

variable {F : Type*} [Field F] {m : ℕ} {ϖ : Fˣ}
local notation "G" => GeneralLinear (m+1) F

private def rotDiag (m : ℕ) (ϖ : Fˣ) (i : Fin (m+1)) : Fˣ := if i = Fin.last m then ϖ else 1

/-- Rotation with the uniformizer in the lower left corner. -/
def kpAffineRotation (m : ℕ) (ϖ : Fˣ) : GeneralLinear (m+1) F :=
  diagonalUnits (rotDiag m ϖ) * permutation (m+1) F (finRotate (m+1))⁻¹

namespace kpAffineRotation

theorem det : determinant (kpAffineRotation m ϖ) = (-1)^m * ϖ := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, kpAffineRotation, Units.val_mul,
    Iwasawa.diagonalUnits_val, permutation_coe, inv_inv, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_permutation, sign_finRotate]
  simp only [rotDiag, apply_ite ((↑) : Fˣ → F), Units.val_one, Fintype.prod_ite_eq']
  push_cast
  ring

private theorem entry (g : G) (i j : Fin (m+1)) :
    (kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹) i j =
      (rotDiag m ϖ i : F) * g (finRotate (m+1) i) (finRotate (m+1) j) * (rotDiag m ϖ j : F)⁻¹ := by
  let d := rotDiag m ϖ
  let w := (finRotate (m+1))⁻¹
  let P := permutation (m+1) F w
  have he : kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹ =
      diagonalUnits d * (P * g * P⁻¹) * diagonalUnits d⁻¹ := by
    rw [map_inv]
    simp only [kpAffineRotation, P, w, d, mul_inv_rev, mul_assoc]
  rw [he]
  change (Matrix.diagonal (fun k => (d k : F)) * (P * g * P⁻¹).val *
    Matrix.diagonal (fun k => ((d⁻¹ k : Fˣ) : F))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, permutation_conjugate_entry]
  simp only [w, inv_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, d]

private theorem sub_entry (g : G) (i j : Fin (m+1)) :
    ((kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹).val - 1) i j =
      (rotDiag m ϖ i : F) * (g.val - 1) (finRotate (m+1) i) (finRotate (m+1) j) *
        (rotDiag m ϖ j : F)⁻¹ := by
  have hone := entry (ϖ := ϖ) (1 : G) i j
  rw [mul_one, mul_inv_cancel] at hone
  rw [Matrix.sub_apply, Matrix.sub_apply, mul_sub, sub_mul, entry]
  congr 1

variable [ValuativeRel F]

private theorem radical (hϖ : IsUniformizingElement (valuation F) ϖ) (g : G)
    (hg : IsIwahoriRadical (g.val - 1)) :
    IsIwahoriRadical ((kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹).val - 1) := by
  intro i j
  rw [sub_entry]
  have h := hg (finRotate (m+1) i) (finRotate (m+1) j)
  by_cases hi : i = Fin.last m
  · by_cases hj : j = Fin.last m
    · subst i j
      rw [mul_comm, inv_mul_cancel_left₀ (Units.ne_zero _)]
      exact ⟨h.1, fun _ => h.2 le_rfl⟩
    · simp only [rotDiag, ite_eq_left hi, ite_eq_right hj, Units.val_one, inv_one, mul_one]
      have ht := val_mul_lt_one_left hϖ.1 h.1
      exact ⟨ht.le, fun _ => ht⟩
  · simp only [rotDiag, ite_eq_right hi, Units.val_one, one_mul]
    by_cases hj : j = Fin.last m
    · rw [ite_eq_left hj, mul_comm]
      exact ⟨val_inv_mul_le_one hϖ (h.2 (by rw [hj, finRotate_last]; exact Fin.zero_le _)),
        fun hji => (hi (le_antisymm (Fin.le_last _) (hj ▸ hji))).elim⟩
    · rw [ite_eq_right hj, Units.val_one, inv_one, mul_one]
      refine ⟨h.1, fun hji => h.2 ?_⟩
      rw [Fin.le_def, finRotate_val_of_ne_last hj, finRotate_val_of_ne_last hi]
      exact Nat.add_le_add_right hji 1

theorem mem (hϖ : IsUniformizingElement (valuation F) ϖ) {g : G} (hg : g ∈ iwahoriRadical m) :
    kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹ ∈ iwahoriRadical m := by
  rw [mem_iwahoriRadical_iff, conj_inv]
  exact ⟨radical hϖ g (mem_iwahoriRadical_iff.mp hg).1,
    radical hϖ g⁻¹ (mem_iwahoriRadical_iff.mp hg).2⟩

omit [ValuativeRel F] in
private theorem weight_eq (i : Fin (m+1)) : weight ϖ i = (rotDiag m ϖ i : F)⁻¹ := by
  by_cases hi : i = Fin.last m <;> simp [weight, rotDiag, hi]

theorem rotate (g : G) (i : Fin (m+1)) :
    groupCoord ϖ (kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹) i =
      groupCoord ϖ g (finRotate (m+1) i) := by
  unfold groupCoord coord
  rw [sub_entry, weight_eq, weight_eq, ← mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _), mul_comm]

theorem affineForm_eq (g : G) (t : Residue F) :
    affineForm ϖ (fun _ => t) (kpAffineRotation m ϖ * g * (kpAffineRotation m ϖ)⁻¹) =
      affineForm ϖ (fun _ => t) g := by
  unfold affineForm
  simp_rw [rotate]
  exact Equiv.sum_comp (finRotate (m+1)) (fun i => t * groupCoord ϖ g i)

end kpAffineRotation

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem isKPCharacterTest_affineGenericTest (hϖ : IsUniformizingElement (valuation F) ϖ)
    (ψ : AddChar (Residue F) ℂ) (r : Fin (m+1) → Residue F) :
    IsKPCharacterTest (iwahoriRadical m) (affineGenericTest ϖ ψ r) := by
  refine ⟨?_, fun _ h => testFunction_of_not_mem ϖ ψ r h, ?_⟩
  · rw [affineGenericTest_apply, testFunction_of_mem ϖ ψ r (one_mem _)]
    simp [affineForm, groupCoord_one]
  · intro g hg x
    simp only [affineGenericTest_apply, testFunction_mul_left ψ r hϖ hg,
      testFunction_of_mem ϖ ψ r hg]

/-- The cyclic rotation has determinant a signed uniformizer, preserves the radical,
and fixes each affine character with equal weights. -/
def KPAffineRotationStatement : Prop :=
  ∀ {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) {ϖ : Fˣ}, IsUniformizingElement (valuation F) ϖ →
    let a := kpAffineRotation m ϖ
    determinant a = (-1)^m * ϖ ∧
    ∀ g ∈ iwahoriRadical (F := F) m, a * g * a⁻¹ ∈ iwahoriRadical m ∧
      ∀ (ψ : AddChar (Residue F) ℂ) (t : Residue F),
        affineGenericTest ϖ ψ (fun _ => t) (a * g * a⁻¹) = affineGenericTest ϖ ψ (fun _ => t) g

theorem kpAffineRotation_properties : KPAffineRotationStatement := by
  intro F _ _ _ _ m ϖ hϖ a
  refine ⟨kpAffineRotation.det, fun g hg => ⟨kpAffineRotation.mem hϖ hg, ?_⟩⟩
  intro ψ t
  simp only [a, affineGenericTest_apply, testFunction_of_mem ϖ ψ _ hg,
    testFunction_of_mem ϖ ψ _ (kpAffineRotation.mem hϖ hg), kpAffineRotation.affineForm_eq]

end Langlands.KazhdanPatterson
