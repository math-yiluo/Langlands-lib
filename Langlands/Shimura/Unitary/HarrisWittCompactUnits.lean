import Langlands.Representation.Archimedean.UnitaryMatrixDifferential
import Langlands.Shimura.Unitary.HarrisPositiveCompactBlock

/-! # The positive compact block in Witt coordinates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Algebra.RankOneMatrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)

local notation "J" => Fin (r + 1)
local notation "D" => Fin (r + 2)
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "Mat" => Matrix D D ℂ
local notation "e" => wittConjugation (harrisWitt_indices_ne r)

private def positiveBlockUnits : K →* Matˣ where
  toFun k :=
    { val := harrisPositiveBlock r k 1
      inv := harrisPositiveBlock r ↑(k⁻¹) 1
      val_inv := by
        rw [harrisPositiveBlock_mul, mul_one, ← Matrix.UnitaryGroup.mul_val, mul_inv_cancel]
        exact harrisPositiveBlock_one r
      inv_val := by
        rw [harrisPositiveBlock_mul, mul_one, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel]
        exact harrisPositiveBlock_one r }
  map_one' := Units.ext (harrisPositiveBlock_one r)
  map_mul' k l := Units.ext (by
    change harrisPositiveBlock r ↑(k * l) 1 =
      harrisPositiveBlock r (k : Matrix J J ℂ) 1 * harrisPositiveBlock r (l : Matrix J J ℂ) 1
    rw [harrisPositiveBlock_mul, mul_one, Matrix.UnitaryGroup.mul_val])

/-- Invertible matrices of the positive compact block in Witt coordinates. -/
def harrisWittCompactUnits : K →* Matˣ :=
  (Units.map (e).symm.toMonoidHom).comp (positiveBlockUnits r)

theorem harrisWittCompactUnits_val (k : K) :
    (harrisWittCompactUnits r k : Mat) = (e).symm (harrisPositiveBlock r k 1) := rfl

theorem continuous_harrisWittCompactUnits : Continuous (harrisWittCompactUnits r) := by
  have hblock : Continuous fun k : K => harrisPositiveBlock r k 1 := by
    apply continuous_matrix
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [harrisPositiveBlock_last, harrisPositiveBlock_castSucc_last,
        harrisPositiveBlock_last_castSucc, harrisPositiveBlock_castSucc]
    all_goals first | exact continuous_const | exact continuous_subtype_val.matrix_elem _ _
  have hval : Continuous fun k : K => (harrisWittCompactUnits r k : Mat) :=
    (e).symm.toLinearMap.toContinuousLinearMap.continuous.comp hblock
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  have hinv : (fun k : K => (↑((harrisWittCompactUnits r k)⁻¹) : Mat)) =
      fun k : K => (harrisWittCompactUnits r k⁻¹ : Mat) := by
    funext k
    rw [map_inv]
  rw [hinv]
  exact hval.comp continuous_inv

theorem harrisWittProjection_positiveCompactLie (X : Matrix J J ℂ) :
    harrisWittProjection d r (harrisPositiveCompactLie d r X) =
      (e).symm (harrisPositiveBlock r X 0) := by
  change (e).symm ((harrisPositiveCompactLie d r X).matrices d) = _
  rw [harrisPositiveCompactLie_matrices, Pi.single_eq_same]

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_harrisWittCompactUnits (γ : ℝ → K) (X : Matrix J J ℂ)
    (hγ : ∀ i j, HasDerivAt (fun t => (γ t : Matrix J J ℂ) i j) (X i j) 0) (i j : D) :
    HasDerivAt (fun t => (harrisWittCompactUnits r (γ t) : Mat) i j)
      ((e).symm (harrisPositiveBlock r X 0) i j) 0 := by
  have hB : HasDerivAt (fun t => harrisPositiveBlock r (γ t) 1) (harrisPositiveBlock r X 0) 0 := by
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [harrisPositiveBlock_last, harrisPositiveBlock_castSucc_last,
        harrisPositiveBlock_last_castSucc, harrisPositiveBlock_castSucc]
    all_goals first | exact hasDerivAt_const _ _ | exact hγ _ _
  let L := (e).symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hB
  exact hasDerivAt_entry h i j

/-- The compact restriction of a Witt-coordinate matrix representation
differentiates to its Lie action on the positive block. -/
theorem harrisWittCompactUnits_hasDifferential (A : FiniteMatrixRepresentation (r + 2)) :
    HasUnitaryMatrixDifferential (A.group.comp (harrisWittCompactUnits r))
      ((A.lie.comp (harrisWittProjection d r)).comp (harrisPositiveCompactLie d r)).toLinearMap := by
  intro γ X hX h₀ hγ v ℓ
  let Y := harrisWittProjection d r (harrisPositiveCompactLie d r X)
  have hγ' (i j : D) : HasDerivAt (fun t => (harrisWittCompactUnits r (γ t) : Mat) i j) (Y i j) 0 := by
    change HasDerivAt _ (harrisWittProjection d r (harrisPositiveCompactLie d r X) i j) 0
    rw [harrisWittProjection_positiveCompactLie]
    exact hasDerivAt_harrisWittCompactUnits r γ X hγ i j
  have hInv (i j : J) : HasDerivAt (fun t => (↑((γ t)⁻¹) : Matrix J J ℂ) i j) (-X i j) 0 := by
    have h : HasDerivAt (fun t => (star (γ t : Matrix J J ℂ)) i j) ((star X) i j) 0 :=
      (hγ j i).star
    rw [hX, Matrix.neg_apply] at h
    exact h
  apply A.derivative_coeff (fun t => harrisWittCompactUnits r (γ t)) Y (by rw [h₀, map_one]) hγ'
  intro i j
  have h := hasDerivAt_harrisWittCompactUnits r (fun t => (γ t)⁻¹) (-X) hInv i j
  have hY : (e).symm (harrisPositiveBlock r (-X) 0) = -Y := by
    rw [← harrisWittProjection_positiveCompactLie d r, map_neg, map_neg]
  rw [hY, Matrix.neg_apply] at h
  simpa only [map_inv] using h

end Langlands.Shimura
