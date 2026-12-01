import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights

/-! # The matrix height of the identity representation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange

open GroupScheme HarishChandraSchwartz

attribute [local instance] GroupScheme.GeneralLinear.algebraicPointTopologyIsAffine
  Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology rationalWeightsTopology

universe u

/-- The rational height of the identity representation of `GL_n` equals the matrix height. -/
theorem rationalHeight_id_eq_matrixHeight
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [Nonempty (Fin n)] (g : GeneralLinear n F) :
    rationalHeight (F := F)
      (𝟙 (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))
      ((GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F).symm g) =
      matrixHeight F n g := by
  let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
  let ρ : MatrixRepresentation X (Fin n) := 𝟙 X
  have hmatrix : ρ.rationalMatrix (e.symm g) = e (e.symm g) := by
    apply Units.ext
    ext i j
    rw [MatrixRepresentation.rationalMatrix_apply_apply,
      GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv_apply,
      GroupScheme.GeneralLinear.rationalPointsEquiv_apply_apply]
    have hid : e.symm g ≫ ρ.hom.hom = e.symm g := Category.comp_id _
    rw [hid]
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have hentry (A : Matrix (Fin n) (Fin n) F) :
      HarishChandraSchwartz.entryNorm A = BaseChange.entryNorm F n A :=
    le_antisymm (HarishChandraSchwartz.entryNorm_le fun i j => le_entryNorm A i j)
      (BaseChange.entryNorm_le (HarishChandraSchwartz.entryNorm_nonneg _) fun i j =>
        norm_le_entryNorm A i j)
  change Real.log (HarishChandraSchwartz.glNorm
    (ρ.rationalMatrix (e.symm g))) = _
  rw [hmatrix, e.apply_symm_apply, HarishChandraSchwartz.glNorm, hentry, hentry, matrixHeight]

/-- An additive comparison of nonnegative heights bounds their negative powers. -/
theorem rpow_neg_le_of_height_le_add {a b C s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hs : 0 ≤ s) (h : a ≤ C + b) :
    (1 + b) ^ (-s) ≤ (1 + C) ^ s * (1 + a) ^ (-s) := by
  have ha' : 0 < 1 + a := by positivity
  have hb' : 0 < 1 + b := by positivity
  have hC' : 0 < 1 + C := by positivity
  have hprod : 1 + a ≤ (1 + C) * (1 + b) := by
    nlinarith only [h, mul_nonneg hC hb]
  have hp := Real.rpow_le_rpow_of_nonpos ha' hprod (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hC'.le hb'.le, Real.rpow_neg hC'.le, ← div_eq_inv_mul] at hp
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hC' s)).mp hp |>.trans_eq (mul_comm _ _)

end Langlands.BaseChange
