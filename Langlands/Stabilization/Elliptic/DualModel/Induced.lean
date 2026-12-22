import Langlands.Stabilization.Elliptic.DualModel.Chevalley
import Langlands.GroupScheme.MatrixRepresentation.DirectSum
import Langlands.GroupScheme.MatrixRepresentation.Reindex
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The representation induced from the pinned outer action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base)

/-- The block of index `q`: the Chevalley embedding twisted by the pinned automorphism of
`φ q⁻¹`. -/
abbrev block (q : Q) : MatrixRepresentation (complexDual D) (Fin (cdata D).n) :=
  (embedding D).restrict (dualPinnedAction D (φ q)⁻¹).asIso.hom

omit [Fintype Q] [DecidableEq Q] in
theorem block_rationalMatrix (q : Q) (x : DualPoints D) :
    (block D φ q).rationalMatrix x = mat D (dualPointAction D (φ q)⁻¹ x) :=
  MatrixRepresentation.rationalMatrix_restrict _ _ x

/-- The index set of the induced representation. -/
abbrev Idx := Σ _ : Q, Fin (cdata D).n

/-- The size of the induced representation. -/
abbrev bigN : ℕ := Fintype.card (Idx D (Q := Q))

/-- A numbering of the index set. -/
def idxEquiv : Idx D (Q := Q) ≃ Fin (bigN D (Q := Q)) := Fintype.equivFin _

/-- The induced representation as an actual matrix representation. -/
def bigRep : MatrixRepresentation (complexDual D) (Fin (bigN D (Q := Q))) :=
  (MatrixRepresentation.directSum (block D φ)).reindex (idxEquiv D)

/-- Its matrices on complex points. -/
def rep : DualPoints D →* GL (Fin (bigN D (Q := Q))) ℂ := (bigRep D φ).rationalMatrix

theorem rep_val (h : DualPoints D) :
    (rep D φ h : Matrix _ _ ℂ) =
      (Matrix.blockDiagonal' fun q : Q =>
        (mat D (dualPointAction D (φ q)⁻¹ h) : Matrix (Fin (cdata D).n) (Fin (cdata D).n) ℂ)).submatrix
          (idxEquiv D).symm (idxEquiv D).symm := by
  have h1 : rep D φ h =
      Chevalley.reindexGL (idxEquiv D)
        ((MatrixRepresentation.directSum (block D φ)).rationalMatrix h) := by
    change Matrix.GeneralLinearGroup.map _
      (((MatrixRepresentation.directSum (block D φ)).reindex (idxEquiv D)).pointMatrix _ h) = _
    rw [MatrixRepresentation.reindex_pointMatrix, ← MatrixRepresentation.reindexGL_map]
    rfl
  rw [h1, MatrixRepresentation.reindexGL_val, MatrixRepresentation.directSum_rationalMatrix_val]
  congr 2

/-- The entry of the induced matrix at two indices. -/
theorem rep_apply (h : DualPoints D) (q q' : Q) (i j : Fin (cdata D).n) :
    (rep D φ h : Matrix _ _ ℂ) (idxEquiv D ⟨q, i⟩) (idxEquiv D ⟨q', j⟩) =
      if q = q' then (mat D (dualPointAction D (φ q)⁻¹ h) : Matrix _ _ ℂ) i j else 0 := by
  rw [rep_val, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases hq : q = q'
  · subst hq
    rw [Matrix.blockDiagonal'_apply_eq]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hq]
    simp [hq]

theorem rep_injective : Function.Injective (rep D φ) := by
  intro h h' hh
  apply mat_injective D
  apply Units.ext
  ext i j
  have e1 := rep_apply D φ h 1 1 i j
  have e2 := rep_apply D φ h' 1 1 i j
  rw [hh, e2] at e1
  simpa using e1.symm

/-- The permutation of the index set by left translation of the block index by `p⁻¹`. -/
def blockPerm (p : Q) : Equiv.Perm (Idx D (Q := Q)) where
  toFun x := ⟨p⁻¹ * x.1, x.2⟩
  invFun x := ⟨p * x.1, x.2⟩
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype Q] [DecidableEq Q] in
theorem blockPerm_mul (p p' : Q) : blockPerm D (p * p') = blockPerm D p' * blockPerm D p := by
  ext x
  · simp [blockPerm, mul_assoc]
  · rfl

/-- The invertible permutation matrix of a permutation. -/
def permUnit {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) : GL n ℂ where
  val := σ.permMatrix ℂ
  inv := σ⁻¹.permMatrix ℂ
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

theorem permUnit_mul {n : Type} [Fintype n] [DecidableEq n] (σ τ : Equiv.Perm n) :
    permUnit (σ * τ) = permUnit τ * permUnit σ := by
  apply Units.ext
  exact Matrix.permMatrix_mul σ τ

theorem permUnit_conj {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (g : GL n ℂ) :
    ((permUnit σ * g * (permUnit σ)⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      (g : Matrix n n ℂ).submatrix σ σ := by
  change σ.toPEquiv.toMatrix * (g : Matrix n n ℂ) * (σ⁻¹).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- The block permutation matrices, realizing the pinned outer action. -/
def blockShift : Q →* GL (Fin (bigN D (Q := Q))) ℂ where
  toFun p := permUnit ((idxEquiv D).permCongr (blockPerm D p))
  map_one' := by
    apply Units.ext
    have : blockPerm D (1 : Q) = 1 := by ext x <;> simp [blockPerm]
    have h2 : (idxEquiv D).permCongr (1 : Equiv.Perm (Idx D (Q := Q))) = 1 := by
      ext x
      simp [Equiv.permCongr_def]
    rw [this, h2]
    exact Matrix.permMatrix_one
  map_mul' p p' := by
    rw [blockPerm_mul, Equiv.permCongr_mul, permUnit_mul]

theorem blockShift_conj (p : Q) (h : DualPoints D) :
    blockShift D p * rep D φ h * (blockShift D p)⁻¹ = rep D φ (dualPointAction D (φ p) h) := by
  apply Units.ext
  rw [show blockShift D p = permUnit ((idxEquiv D).permCongr (blockPerm D p)) from rfl,
    permUnit_conj]
  ext a b
  obtain ⟨⟨q, i⟩, rfl⟩ := (idxEquiv D).surjective a
  obtain ⟨⟨q', j⟩, rfl⟩ := (idxEquiv D).surjective b
  have hp : ∀ (r : Q) (k : Fin (cdata D).n),
      ((idxEquiv D).permCongr (blockPerm D p)) (idxEquiv D ⟨r, k⟩) = idxEquiv D ⟨p⁻¹ * r, k⟩ := by
    intro r k
    simp [Equiv.permCongr_def, blockPerm]
  rw [Matrix.submatrix_apply, hp, hp, rep_apply, rep_apply]
  by_cases hq : q = q'
  · subst hq
    have e : (φ (p⁻¹ * q))⁻¹ = (φ q)⁻¹ * φ p := by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv]
    simp only [eq_self, ite_true]
    rw [e, map_mul, MulAut.mul_apply]
  · have hq' : ¬ p⁻¹ * q = p⁻¹ * q' := fun h => hq (mul_left_cancel h)
    simp [hq, hq']

end Langlands.Stabilization.Elliptic.DualModelConstruction
