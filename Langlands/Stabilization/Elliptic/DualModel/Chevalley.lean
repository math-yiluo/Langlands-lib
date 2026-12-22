import Langlands.Ngo.Endoscopy.NormalizerProof
import Langlands.GroupScheme.MatrixRepresentationPolynomialImage
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.SplitExistence.RootBound
import Langlands.GroupScheme.FlagCoreTorus
import Langlands.GroupScheme.MatrixRepresentation.VectorGroupPolynomial

/-! # The pinned complex dual group in its Chevalley matrix coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.GroupScheme.FlagCore

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0})

/-- The chosen Chevalley group realizing the complex dual. -/
abbrev chev := basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base

/-- Its Chevalley data. -/
abbrev cdata := (basedLieData (dualDatum D).datum (dualDatum D).base).toChevalleyData

/-- The closed matrix embedding of the complex dual. -/
abbrev embedding : MatrixRepresentation (complexDual D) (Fin (cdata D).n) := (chev D).i

/-- Complex points of the dual group as matrices. -/
def mat : DualPoints D →* GL (Fin (cdata D).n) ℂ := (embedding D).rationalMatrix

theorem mat_injective : Function.Injective (mat D) := by
  have := (chev D).mono_i
  exact MatrixRepresentation.rationalMatrix_injective (embedding D)

theorem mat_dualSection (κ : DualTorus D) :
    mat D (dualSection D κ) = (cdata D).torusHom κ := by
  have h1 : (dualTorusInclusion D) ≫ (chev D).i = (cdata D).torusToGL ℂ := (chev D).t_comp
  have h2 : dualSection D κ ≫ (embedding D).hom.hom =
      dualTorusSections D κ ≫ ((cdata D).torusToGL ℂ).hom.hom := by
    rw [← h1]
    rfl
  change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
    (GeneralLinear.pointsEquiv _ _ _ (dualSection D κ ≫ (embedding D).hom.hom)) = _
  rw [h2, pointsEquiv_torusToGL]
  refine ((cdata D).torusHom_map _ _).trans ?_
  congr 1
  ext y
  simp only [dualTorusSections, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- The complex point of the additive group with coordinate `r`. -/
def gaPoint (r : ℂ) : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ (Gak ℂ).X :=
  baseAffineTestIso.hom ≫ VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r)

theorem gaPoint_add (r s : ℂ) : gaPoint (r + s) = gaPoint r * gaPoint s := by
  rw [gaPoint, gaPoint, gaPoint, ← MonObj.comp_mul]
  congr 1
  rw [← VectorGroup.affinePoint_add]
  rfl

/-- The complex point `x_j(r)` of the root group of the dual root `j`. -/
def rootPoint (j : D.I) (r : ℂ) : DualPoints D :=
  gaPoint r ≫ ((chev D).u j).hom.hom

theorem rootPoint_add (j : D.I) (r s : ℂ) :
    rootPoint D j (r + s) = rootPoint D j r * rootPoint D j s := by
  rw [rootPoint, rootPoint, rootPoint, gaPoint_add, MonObj.mul_comp]

theorem mat_rootPoint (j : D.I) (r : ℂ) : mat D (rootPoint D j r) = (cdata D).x j r := by
  have h1 : (chev D).u j ≫ (chev D).i = (cdata D).rootToGL ℂ j := (chev D).u_comp j
  change (embedding D).rationalMatrix (baseAffineTestIso.hom ≫
    (VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r) ≫ ((chev D).u j).hom.hom)) = _
  rw [rationalMatrix_baseAffineTestIso, MatrixRepresentation.affineMatrix_apply]
  have h2 : (VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r) ≫
      ((chev D).u j).hom.hom) ≫ (embedding D).hom.hom =
      VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r) ≫
        ((cdata D).rootToGL ℂ j).hom.hom := by
    rw [← h1, Category.assoc]
    rfl
  rw [h2]
  refine ((cdata D).affinePointsEquiv_rootToGL ℂ j _).trans ?_
  congr 1
  change (Multiplicative.toAdd (Corepresented.affinePointsEquiv _ _ _
    (VectorGroup.affinePoint (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ)) (fun _ => r)))) 0 = r
  rw [VectorGroup.affinePointsEquiv_affinePoint]
  rfl

/-- Conjugation of a dual root group by the dual torus, on complex points. -/
theorem dualSection_conj_rootPoint (κ : DualTorus D) (j : D.I) (r : ℂ) :
    dualSection D κ * rootPoint D j r * (dualSection D κ)⁻¹ =
      rootPoint D j ((κ (Multiplicative.ofAdd (D.datum.coroot j)) : ℂ) * r) := by
  apply mat_injective D
  rw [map_mul, map_mul, map_inv, mat_dualSection, mat_rootPoint, mat_rootPoint]
  exact (cdata D).torusHom_conj_x κ j r

end Langlands.Stabilization.Elliptic.DualModelConstruction
