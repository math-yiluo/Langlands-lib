import Langlands.Global.RealSplitTorusPositiveParameters
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Shimura.Unitary.Signature
import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology
import Langlands.Shimura.Unitary.SimilitudePositiveScalarProduct
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Shimura.Unitary.UnitaryLastRowHaar

/-! # Coordinates of definite real similitudes -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Archimedean Langlands.Global.PositiveRealTorus Langlands.GroupScheme
  Langlands.Shimura

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev adj (n : ℕ) : AlgebraInvolution ℝ (Mat n) := AlgebraInvolution.ofStar

/-- The all-positive signature has the ordinary conjugate transpose as its adjoint. -/
theorem signatureAdjoint_definite (n : ℕ) :
    signatureAdjoint n n = AlgebraInvolution.ofStar := by
  change signatureAdjoint n n = adj n
  have h : signatureMatrix n n = 1 := by
    simp [signatureMatrix]
  have hlinear : (signatureAdjoint n n).linear = (adj n).linear := by
    ext a : 1
    change signatureMatrix n n * star a * signatureMatrix n n = star a
    rw [h, one_mul, mul_one]
  generalize signatureAdjoint n n = σ at hlinear ⊢
  generalize adj n = τ at hlinear ⊢
  cases σ
  cases τ
  cases hlinear
  rfl

private theorem multiplier_pos {n : ℕ} (hn : 0 < n) (g : (adj n).similitudes) :
    0 < ((adj n).multiplier g : ℝ) := by
  let i : Fin n := ⟨0, hn⟩
  let a : Mat n := g.val.1
  let r : ℝˣ := (adj n).multiplier g
  have h : a * star a = algebraMap ℝ (Mat n) (r : ℝ) :=
    ((adj n).mem_similitudes_iff g.val).mp g.property
  have hrow : (∑ j, a i j * star (a i j)) = (r : ℂ) := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.algebraMap_matrix_apply] using
      congrArg (fun m : Mat n => m i i) h
  have hre : (∑ j, Complex.normSq (a i j)) = (r : ℝ) := by
    simpa only [map_sum, Complex.reAddGroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re] using congrArg Complex.reAddGroupHom hrow
  have hnonneg : 0 ≤ (r : ℝ) :=
    hre ▸ Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (a i j)
  exact lt_of_le_of_ne hnonneg (Units.ne_zero r).symm

section PositiveProduct

variable {A : Type} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsModuleTopology ℝ A] (σ : AlgebraInvolution ℝ A)

private theorem continuous_scalarUnits :
    Continuous (AlgebraInvolution.scalarUnits (R := ℝ) (A := A)) := by
  exact (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℝ A)).units_map _

private theorem continuous_scalarSimilitude : Continuous σ.scalarSimilitude := by
  exact ((continuous_scalarUnits (A := A)).prodMk (continuous_id.pow 2)).subtype_mk _

private def positiveScalarContinuousEquiv
    (hpos : ∀ g : σ.similitudes, 0 < (σ.multiplier g : ℝ)) :
    Units.posSubgroup ℝ × σ.unitary ≃ₜ* σ.similitudes := by
  let e := σ.positiveScalarUnitaryEquiv hpos
  refine ⟨e, ?_, ?_⟩
  · have hs : Continuous fun p : Units.posSubgroup ℝ × σ.unitary =>
        σ.scalarSimilitude p.1.val :=
      (continuous_scalarSimilitude σ).comp (continuous_subtype_val.comp continuous_fst)
    have hu : Continuous σ.unitaryInclusion :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact hs.mul (hu.comp continuous_snd)
  · have he (g : σ.similitudes) : σ.positiveScalarUnitaryProduct (e.symm g) = g :=
      e.apply_symm_apply g
    have hroot (g : σ.similitudes) :
        ((e.symm g).1.val : ℝ) = Real.sqrt (σ.multiplier g : ℝ) := by
      have h := congrArg (fun x : σ.similitudes => (σ.multiplier x : ℝ)) (he g)
      change ((e.symm g).1.val : ℝ) ^ 2 * 1 = (σ.multiplier g : ℝ) at h
      rw [mul_one] at h
      rw [← h, Real.sqrt_sq (e.symm g).1.property.le]
    have hr : Continuous fun g : σ.similitudes => ((e.symm g).1.val : ℝ) := by
      exact (Real.continuous_sqrt.comp (Units.continuous_val.comp
        (continuous_snd.comp continuous_subtype_val))).congr fun g => (hroot g).symm
    have hunit : Continuous fun g : σ.similitudes => (e.symm g).1.val := by
      refine Units.continuous_iff.mpr ⟨hr, ?_⟩
      simp only [Units.val_inv_eq_inv_val]
      exact hr.inv₀ (fun g => Units.ne_zero (e.symm g).1.val)
    have hnormalize (g : σ.similitudes) :
        (e.symm g).2.val =
          (AlgebraInvolution.scalarUnits (e.symm g).1.val)⁻¹ * g.val.1 := by
      have h := congrArg (fun x : σ.similitudes => x.val.1) (he g)
      change AlgebraInvolution.scalarUnits (e.symm g).1.val * (e.symm g).2.val = _ at h
      rw [← h, inv_mul_cancel_left]
    have hnorm : Continuous fun g : σ.similitudes => (e.symm g).2.val :=
      (((continuous_scalarUnits (A := A)).comp hunit).inv.mul
        (continuous_fst.comp continuous_subtype_val)).congr fun g => (hnormalize g).symm
    exact (hunit.subtype_mk _).prodMk (hnorm.subtype_mk _)

end PositiveProduct

private def unitaryUnitsEquiv (n : ℕ) :
    unitaryCompact ℂ n ≃ₜ* (adj n).unitary where
  toFun g := ⟨g.val, ((adj n).mem_unitary_iff g.val).mpr
    (Unitary.mem_iff.mp g.property).2⟩
  invFun g := ⟨g.val, (Units.isUnit g.val).mem_unitary_iff_mul_star_self.mpr
    (((adj n).mem_unitary_iff g.val).mp g.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

local notation "Rpos" => ℝ≥0ˣ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

private def matrixProduct (n : ℕ) (hn : 0 < n) :
    Rpos × U n ≃ₜ* (adj n).similitudes := by
  let r := positiveUnitEquiv ℝ
  let u := (unitaryMatrixUnitsEquiv n).trans (unitaryUnitsEquiv n)
  let a : Rpos × U n ≃ₜ* Units.posSubgroup ℝ × (adj n).unitary :=
    ⟨r.toMulEquiv.prodCongr u.toMulEquiv,
      (r.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd),
      (r.symm.continuous.comp continuous_fst).prodMk (u.symm.continuous.comp continuous_snd)⟩
  letI : IsModuleTopology ℝ (Mat n) := isModuleTopologyOfFiniteDimensional
  exact a.trans (positiveScalarContinuousEquiv (adj n) (multiplier_pos hn))

private theorem matrixProduct_scalar (n : ℕ) (hn : 0 < n) (r : Rpos) :
    matrixProduct n hn (r, 1) = (adj n).scalarSimilitude (positiveUnitMap ℝ r) := by
  change (adj n).scalarSimilitude (positiveUnitMap ℝ r) *
    (adj n).unitaryInclusion (((unitaryMatrixUnitsEquiv n).trans (unitaryUnitsEquiv n)) 1) = _
  rw [map_one, map_one, mul_one]

section RealPoints

variable {k A κ : Type} [Field k] [Ring A] [Algebra k A] [Algebra k ℝ] [Fintype κ]
  (b : Module.Basis κ k A) (σ : AlgebraInvolution k A) {n : ℕ}
  (e : ℝ ⊗[k] A ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)

private local instance : TopologicalSpace (ℝ ⊗[k] A) := moduleTopology ℝ _

private local instance :
    TopologicalSpace ((AlgebraInvolution.SchemeModel.groupScheme b σ).affinePoints
      (CommAlgCat.of k ℝ)) :=
  (AlgebraInvolution.SchemeModel.groupScheme b σ).affinePointsTopologicalSpace
    (CommAlgCat.of k ℝ)

private def transportSimilitudes (he : ∀ x, e (σ.baseChange ℝ x) = adj n (e x)) :
    σ.Points ℝ ≃ₜ* (adj n).similitudes := by
  letI : IsModuleTopology ℝ (Mat n) := isModuleTopologyOfFiniteDimensional
  letI : ContinuousAdd (ℝ ⊗[k] A) := IsModuleTopology.toContinuousAdd ℝ _
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  refine ⟨(σ.baseChange ℝ).similitudesEquiv (adj n) e he, ?_, ?_⟩
  · exact (((hf.units_map e.toMonoidHom).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  · exact (((hb.units_map e.symm.toMonoidHom).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

private theorem transportSimilitudes_scalar
    (he : ∀ x, e (σ.baseChange ℝ x) = adj n (e x)) (r : ℝˣ) :
    transportSimilitudes σ e he ((σ.baseChange ℝ).scalarSimilitude r) =
      (adj n).scalarSimilitude r := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (Units.ext rfl)
  exact e.commutes (r : ℝ)

/-- An involution-preserving definite matrix chart splits the real points into
positive scalars and unitary matrices. -/
def definiteRealCoordinates (hn : 0 < n)
    (he : ∀ x, e (σ.baseChange ℝ x) = signatureAdjoint n n (e x)) :
    (AlgebraInvolution.SchemeModel.groupScheme b σ).affinePoints (CommAlgCat.of k ℝ) ≃ₜ*
      Rpos × U n :=
  let h := fun x => (he x).trans (congrArg (fun τ : AlgebraInvolution ℝ (Mat n) => τ (e x))
    (signatureAdjoint_definite n))
  ((AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv b σ ℝ).trans
    (transportSimilitudes σ e h)).trans (matrixProduct n hn).symm

/-- The central torus sends a positive real unit to the same scalar coordinate
and to the identity unitary matrix. -/
theorem definiteRealCoordinates_scalar (hn : 0 < n)
    (he : ∀ x, e (σ.baseChange ℝ x) = signatureAdjoint n n (e x)) (r : Rpos) :
    definiteRealCoordinates b σ e hn he
      ((Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k ℝ)).symm (positiveUnitMap ℝ r) ≫
        (AlgebraInvolution.SchemeModel.scalarTorus b σ).hom.hom) = (r, 1) := by
  apply (matrixProduct n hn).injective
  simp only [definiteRealCoordinates, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv_apply,
    matrixProduct_scalar]
  rw [AlgebraInvolution.SchemeModel.affinePointsEquiv_scalarTorus σ b
    (CommAlgCat.of k ℝ), MulEquiv.apply_symm_apply, transportSimilitudes_scalar]

end RealPoints

end Langlands.BaseChange.Unitary
