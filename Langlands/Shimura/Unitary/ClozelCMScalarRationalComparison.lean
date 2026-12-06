import Langlands.Shimura.Unitary.ClozelCMScalarPoints
import Langlands.Shimura.Unitary.ClozelUnitaryScalarSigns
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre

/-! # Compatibility of CM scalar points with rational scalars -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.GroupScheme Langlands.Global AdelicFunctoriality
open Langlands.Algebra (algebraMap_conjugateNorm)
open AlgebraInvolution SchemeModel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F]

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "S₀" => (Gm (Spec (CommRingCat.of ℚ))).toGrp
local notation "Sₗ" => (Gm (Spec (CommRingCat.of L))).toGrp
local notation "W" => AffineWeil.groupScheme ℚ L Sₗ
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G (scalarTorus D.rationalBasis σ)

private local instance : IsAffine (Sₗ).X.left := by
  have : IsAffine (Gm.relativeLaurent (CommRingCat.of L)).left := by
    dsimp [Gm.relativeLaurent]
    infer_instance
  exact IsAffine.of_isIso (Gm.relativeLaurentIso (CommRingCat.of L)).hom.left

set_option maxHeartbeats 850000 in
/-- A CM scalar tensor coming from the coefficient algebra is the scalar similitude. -/
theorem clozelCMScalarSimilitudes_baseScalar (B : CommAlgCat ℚ) (a : Bˣ) :
    D.clozelCMScalarSimilitudes L B (Units.map (algebraMap B (B ⊗[ℚ] L)).toMonoidHom a) =
      ((σ).baseChange B).scalarSimilitude a := by
  let z := Units.map (algebraMap B (B ⊗[ℚ] L)).toMonoidHom a
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let j : B ⊗[ℚ] L →ₐ[B] B ⊗[ℚ] A :=
      Algebra.TensorProduct.map (AlgHom.id B B) ((algebraMap F A).comp (algebraMap L F)).toRatAlgHom
    change j (algebraMap B (B ⊗[ℚ] L) a.val) = algebraMap B (B ⊗[ℚ] A) a.val
    exact j.commutes a.val
  · apply Units.ext
    apply Algebra.TensorProduct.includeLeft_injective (S := B) (algebraMap ℚ L).injective
    change algebraMap B (B ⊗[ℚ] L)
        (((σ).baseChange B).multiplier (D.clozelCMScalarSimilitudes L B z)).val =
      algebraMap B (B ⊗[ℚ] L) (((σ).baseChange B).multiplier
        (((σ).baseChange B).scalarSimilitude a)).val
    rw [clozelCMScalarSimilitudes_multiplier, AlgebraInvolution.multiplier_scalarSimilitude]
    simp only [Units.coe_map]
    rw [algebraMap_conjugateNorm]
    let c := Langlands.Algebra.tensorConjugation (cmConjugation ℚ L) B
    change algebraMap B (B ⊗[ℚ] L) a.val * c (algebraMap B (B ⊗[ℚ] L) a.val) =
      algebraMap B (B ⊗[ℚ] L) ((a ^ 2 : Bˣ) : B)
    rw [c.commutes, ← _root_.map_mul, Units.val_pow_eq_pow_val, pow_two]

set_option maxHeartbeats 1800000 in
/-- Including a rational idele in the CM ideles gives the rational scalar adelic point. -/
theorem clozelCMScalarIdeles_ideleInclusion (a : Ideles ℚ) :
    D.clozelCMScalarIdeles L (ideleInclusion (K := ℚ) (L := L) a) =
      scalar (clozelScalarAdelicEquiv.symm a) := by
  let B := CommAlgCat.of ℚ (Adeles ℚ)
  let B' := (AffineWeil.tensorFunctor ℚ L).obj B
  let m := Gm.affineUnitsEquiv (CommRingCat.of L) B'
  let p := Units.map (Algebra.TensorProduct.includeRight (R := ℚ) (A := L)
    (B := Adeles ℚ)).toMonoidHom a
  let q := (AffineWeil.pointsEquiv ℚ L Sₗ (Adeles ℚ)).symm (m.symm p)
  let e := (AdelicWeilRestriction.adelicPointsEquiv ℚ L Sₗ).trans
    (Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L (Adeles L)))
  have hq : AffineWeil.pointsEquiv ℚ L Sₗ (Adeles ℚ) q = m.symm p :=
    (AffineWeil.pointsEquiv ℚ L Sₗ (Adeles ℚ)).apply_symm_apply _
  have he : e q = ideleInclusion (K := ℚ) (L := L) a := by
    change Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L (Adeles L))
      (AdelicWeilRestriction.adelicPointsEquiv ℚ L Sₗ q) = _
    rw [AdelicWeilRestriction.adelicPointsEquiv_apply, hq, Gm.affineUnitsEquiv_naturality]
    change Units.map (numberFieldAdeleTensorMap ℚ L).toMonoidHom (m (m.symm p)) = _
    rw [MulEquiv.apply_symm_apply]
    exact Units.ext (numberFieldAdeleTensorMap_one_tmul a.val)
  have hq' : e.symm (ideleInclusion (K := ℚ) (L := L) a) = q :=
    (e.symm_apply_eq).mpr he.symm
  apply (D.rationalAffinePointsEquiv B).injective
  change D.rationalAffinePointsEquiv B
    (GroupScheme.affinePointsTarget W (D.clozelCMScalarSchemeHom L) B
      (e.symm (ideleInclusion (K := ℚ) (L := L) a))) =
    affinePointsEquiv D.rationalBasis σ B
      ((clozelScalarAdelicEquiv.symm a) ≫ (scalarTorus D.rationalBasis σ).hom.hom)
  rw [hq', D.clozelCMScalarSchemeHom_points, affinePointsEquiv_scalarTorus]
  change D.clozelCMScalarSimilitudes L B
    (Units.map (Algebra.TensorProduct.comm ℚ L B).toMonoidHom
      (m (AffineWeil.pointsEquiv ℚ L Sₗ (Adeles ℚ) q))) =
        ((σ).baseChange B).scalarSimilitude (clozelScalarAdelicEquiv (clozelScalarAdelicEquiv.symm a))
  rw [hq, MulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  exact D.clozelCMScalarSimilitudes_baseScalar L B a

end Langlands.Shimura.CentralSimpleUnitaryData
