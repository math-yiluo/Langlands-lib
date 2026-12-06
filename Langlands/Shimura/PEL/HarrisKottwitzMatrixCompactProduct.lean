import Langlands.Representation.Archimedean.ComplexSphericalLieGroup
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct
import Langlands.Shimura.Unitary.DefinitePositivity

/-! # The matrix compact complement as a product of definite unitary groups -/

noncomputable section

open Langlands.Archimedean
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

variable (n : ℕ) {I : Type*} [DecidableEq I] (d : I)

local notation "A" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "J" => harrisMatrixCompactComplement n d
local notation "I₀" => {i : I // i ≠ d}
local notation "D" => Matrix.unitaryGroup (Fin n) ℂ

private theorem complement_coord (g : J) : g.val.val.val d = 1 :=
  congrArg (fun a : HarrisUnitaryGroup n Unit () => a.val.val ())
    (MonoidHom.mem_ker.mp g.property)

private def compactCoordinate (g : J) (i : I₀) : D :=
  ⟨g.val.val.val i.val, by
    have h := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp g.val.property) i.val
    change g.val.val.val i.val *
      signatureAdjoint n (if i.val = d then n - 1 else n) (g.val.val.val i.val) = 1 at h
    rw [ite_eq_right i.property, signatureAdjoint_self_apply] at h
    exact Matrix.mem_unitaryGroup_iff.mpr h⟩

private def compactTupleUnits (p : I₀ → D) (i : I) : Aˣ :=
  if h : i = d then 1 else Unitary.toUnits (p ⟨i, h⟩)

private def pointOfCompactCoordinates (p : I₀ → D) : J := by
  let g : U := ⟨MulEquiv.piUnits.symm (compactTupleUnits n d p), by
    apply (AlgebraInvolution.mem_unitary_iff _ _).mpr
    funext i
    change (compactTupleUnits n d p i).val *
      signatureAdjoint n (if i = d then n - 1 else n) (compactTupleUnits n d p i).val = 1
    by_cases h : i = d
    · simp [compactTupleUnits, h]
    · rw [compactTupleUnits, dite_eq_right h, ite_eq_right h, signatureAdjoint_self_apply]
      exact Matrix.mem_unitaryGroup_iff.mp (p ⟨i, h⟩).property⟩
  refine ⟨g, MonoidHom.mem_ker.mpr ?_⟩
  apply Subtype.ext
  apply Units.ext
  funext u
  change (compactTupleUnits n d p d).val = 1
  simp [compactTupleUnits]

private theorem pointOfCompactCoordinates_entry (p : I₀ → D) (i : I₀) :
    (pointOfCompactCoordinates n d p).val.val.val i.val = (p i : A) := by
  change (compactTupleUnits n d p i.val).val = (p i : A)
  rw [compactTupleUnits, dite_eq_right i.property]
  rfl

/-- The compact complement is the product of the positive-definite unitary places. -/
def harrisMatrixCompactComplementProductEquiv : J ≃* (I₀ → D) where
  toFun := compactCoordinate n d
  invFun := pointOfCompactCoordinates n d
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    funext i
    by_cases h : i = d
    · subst i
      exact (complement_coord n d _).trans (complement_coord n d g).symm
    · exact pointOfCompactCoordinates_entry n d (compactCoordinate n d g) ⟨i, h⟩
  right_inv p := funext fun i => Subtype.ext (pointOfCompactCoordinates_entry n d p i)
  map_mul' _ _ := funext fun _ => Subtype.ext rfl

/-- Every point of the compact complement is an exponential of a real-form
Lie element whose distinguished coordinate vanishes. -/
def HarrisMatrixCompactExponentialStatement : Prop :=
  ∀ c : J, ∃ (Y : HarrisUnitaryLieAlgebra n I) (hY : Y ∈ harrisUnitaryRealForm n I d),
    Y.matrices d = 0 ∧ harrisUnitaryExpCurve Y hY 1 = c.val

theorem harrisMatrixCompactExponential_statement :
    HarrisMatrixCompactExponentialStatement n d := by
  intro c
  choose X hX he using fun i : I₀ =>
    ComplexSphericalLieGroup.exists_skew_exp_eq (c.val.val.val i.val)
      (compactCoordinate n d c i).property
  let Y := HarrisUnitaryLieAlgebra.mk fun i => if h : i = d then 0 else X ⟨i, h⟩
  have hg (i : I) : Y.matrices i = if h : i = d then 0 else X ⟨i, h⟩ := rfl
  have hd : Y.matrices d = 0 := by simp [hg]
  have hY : Y ∈ harrisUnitaryRealForm n I d := by
    change Y.matrices + harrisArchimedeanInvolution n I d Y.matrices = 0
    funext i
    change Y.matrices i + signatureAdjoint n (if i = d then n - 1 else n) (Y.matrices i) = 0
    by_cases hi : i = d
    · subst i
      simp [hd]
    · rw [hg, dite_eq_right hi, ite_eq_right hi, signatureAdjoint_self_apply, hX, add_neg_cancel]
  refine ⟨Y, hY, hd, ?_⟩
  apply Subtype.ext
  apply Units.ext
  funext i
  change NormedSpace.exp ((1 : ℝ) • Y.matrices i) = c.val.val.val i
  rw [one_smul]
  by_cases hi : i = d
  · subst i
    rw [hd, NormedSpace.exp_zero, complement_coord n d c]
  · rw [hg, dite_eq_right hi]
    exact he ⟨i, hi⟩

end Langlands.Shimura.KottwitzReal
