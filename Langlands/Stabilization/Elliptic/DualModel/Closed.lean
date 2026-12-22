import Langlands.Stabilization.Elliptic.DualModel.Induced
import Langlands.Stabilization.Elliptic.DualModel.Zariski
import Langlands.Stabilization.Elliptic.DualModel.Connected
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The induced representation is a closed embedding -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.GroupScheme.FlagCore
open Langlands.Group.AlgebraicMatrixPowers

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)

instance mono_bigRep : Mono (bigRep D φ).hom.hom := by
  constructor
  intro Z g h hgh
  have hp : (bigRep D φ).pointMatrix Z g = (bigRep D φ).pointMatrix Z h := by
    rw [MatrixRepresentation.pointMatrix_apply, MatrixRepresentation.pointMatrix_apply, hgh]
  rw [bigRep, MatrixRepresentation.reindex_pointMatrix,
    MatrixRepresentation.reindex_pointMatrix] at hp
  have hv0 := congrArg Units.val hp
  simp only [MatrixRepresentation.reindexGL_val] at hv0
  have hv : ((MatrixRepresentation.directSum (block D φ)).pointMatrix Z g).val =
      ((MatrixRepresentation.directSum (block D φ)).pointMatrix Z h).val := by
    ext a b
    have := congrFun (congrFun hv0 (idxEquiv D a)) (idxEquiv D b)
    simpa using this
  simp only [MatrixRepresentation.directSum_pointMatrix_val] at hv
  have hb := congrFun (Matrix.blockDiagonal'_injective hv) 1
  have h1 : (block D φ 1).pointMatrix Z g = (block D φ 1).pointMatrix Z h := Units.ext hb
  rw [MatrixRepresentation.pointMatrix_restrict, MatrixRepresentation.pointMatrix_restrict] at h1
  have := (chev D).mono_i
  have h2 := MatrixRepresentation.pointMatrix_injective (embedding D) Z h1
  have h3 := congrArg (· ≫ (dualPinnedAction D (φ 1)⁻¹).asIso.inv.hom.hom) h2
  simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
    Category.comp_id] at h3
  exact h3

theorem isClosedSubgroup_bigRep : IsClosedSubgroup (bigRep D φ) := by
  have := (chev D).smooth
  have := (chev D).affine
  have := (chev D).connected
  have : IsAffineHom (GeneralLinear.groupScheme (Fin (bigN D (Q := Q))) (CommRingCat.of ℂ)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  have : Smooth (GeneralLinear.groupScheme (Fin (bigN D (Q := Q))) (CommRingCat.of ℂ)).X.hom :=
    GeneralLinear.smoothStatement _ _
  exact HomImage.isClosedSubgroup_of_mono (bigRep D φ)

theorem rep_range_eq :
    ((rep D φ).range : Set (GL (Fin (bigN D (Q := Q))) ℂ)) =
      ((bigRep D φ).affineMatrix (CommAlgCat.of (CommRingCat.of ℂ) (CommRingCat.of ℂ))).range := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨baseAffineTestIso.inv ≫ x, ?_⟩
    rw [← rationalMatrix_baseAffineTestIso, Iso.hom_inv_id_assoc]
    rfl
  · rintro ⟨x, rfl⟩
    exact ⟨baseAffineTestIso.hom ≫ x, rationalMatrix_baseAffineTestIso _ x⟩

theorem isPolynomiallyDefined_rep_range : IsPolynomiallyDefined (rep D φ).range := by
  have hc := isClosedSubgroup_bigRep D φ
  have : IsClosedImmersion (bigRep D φ).hom.hom.left := hc
  have h := MatrixRepresentation.affineMatrix_range_isPolynomiallyDefined (bigRep D φ) ℂ
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun g => ?_⟩
  rw [← hS g]
  change g ∈ ((rep D φ).range : Set _) ↔ g ∈
    (((bigRep D φ).affineMatrix (CommAlgCat.of ℂ ℂ)).range : Set _)
  rw [rep_range_eq]

/-- Zariski closedness of the matrix dual group in the entries alone. -/
theorem rep_range_algebraic (x : GL (Fin (bigN D (Q := Q))) ℂ)
    (hx : ∀ p : MvPolynomial (Fin (bigN D (Q := Q)) × Fin (bigN D (Q := Q))) ℂ,
      (∀ y ∈ (rep D φ).range,
        MvPolynomial.eval (fun ij => (y : Matrix _ _ ℂ) ij.1 ij.2) p = 0) →
        MvPolynomial.eval (fun ij => (x : Matrix _ _ ℂ) ij.1 ij.2) p = 0) :
    x ∈ (rep D φ).range :=
  mem_of_forall_entryPolynomial (isPolynomiallyDefined_rep_range D φ) x hx

theorem isConnected_rep_range : IsConnected ((rep D φ).range : Set (GL (Fin (bigN D (Q := Q))) ℂ)) := by
  have := (chev D).smooth
  have := (chev D).affine
  have := (chev D).connected
  have : IsAffine (complexDual D).X.left := isAffine_of_isAffineHom (complexDual D).X.hom
  exact isConnected_range_rationalMatrix (bigRep D φ)

end Langlands.Stabilization.Elliptic.DualModelConstruction
