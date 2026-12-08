import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.CharacterBasisTower

/-! # Matrices of a representation along morphisms into the group scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Matrix

namespace Langlands.GroupScheme.MatrixRepresentation

set_option backward.isDefEq.respectTransparency false

section General

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix of `ρ` along a scheme morphism into the underlying scheme of `G`:
its entries are the pulled-back coordinate functions of `GL_n`. -/
def leftMatrix (ρ : MatrixRepresentation G n) {Y : Scheme.{u}} (y : Y ⟶ G.X.left) :
    Matrix n n Γ(Y, ⊤) :=
  fun r s => (y ≫ ρ.hom.hom.left).appTop (GeneralLinear.entrySection n R r s)

theorem pointMatrix_eq_leftMatrix (ρ : MatrixRepresentation G n) (T : Over (Spec R))
    (x : T ⟶ G.X) : (ρ.pointMatrix T x : Matrix n n Γ(T.left, ⊤)) = ρ.leftMatrix x.left := by
  ext r s
  exact pointMatrix_apply_eq_appTop ρ T x r s

theorem leftMatrix_comp (ρ : MatrixRepresentation G n) {Y Y' : Scheme.{u}} (f : Y' ⟶ Y)
    (y : Y ⟶ G.X.left) : ρ.leftMatrix (f ≫ y) = (ρ.leftMatrix y).map f.appTop := by
  ext r s
  simp only [leftMatrix, Matrix.map_apply, Category.assoc, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

theorem leftMatrix_baseChange (ρ : MatrixRepresentation G n) {R' : CommRingCat.{u}}
    (b : Spec R' ⟶ Spec R) {Y : Scheme.{u}}
    (y : Y ⟶ ((GroupScheme.baseChange b).obj G).X.left) :
    (ρ.baseChange b).leftMatrix y = ρ.leftMatrix (y ≫ pullback.fst G.X.hom b) := by
  let T : Over (Spec R') := Over.mk (y ≫ ((GroupScheme.baseChange b).obj G).X.hom)
  let x : T ⟶ ((GroupScheme.baseChange b).obj G).X := Over.homMk y rfl
  calc (ρ.baseChange b).leftMatrix y
      = ((ρ.baseChange b).pointMatrix T x : Matrix n n Γ(T.left, ⊤)) :=
        (pointMatrix_eq_leftMatrix _ T x).symm
    _ = (ρ.pointMatrix ((Over.map b).obj T) (baseChangePointsEquiv b G T x) :
          Matrix n n Γ(((Over.map b).obj T).left, ⊤)) := by rw [pointMatrix_baseChange]
    _ = ρ.leftMatrix (baseChangePointsEquiv b G T x).left := pointMatrix_eq_leftMatrix _ _ _
    _ = ρ.leftMatrix (y ≫ pullback.fst G.X.hom b) := rfl

/-- The matrix of `ρ` along a morphism from an affine scheme `Spec A`, with
entries in `A`. -/
def specMatrix (ρ : MatrixRepresentation G n) {A : CommRingCat.{u}} (y : Spec A ⟶ G.X.left) :
    Matrix n n A :=
  (ρ.leftMatrix y).map (Scheme.ΓSpecIso A).hom

theorem specMatrix_comp (ρ : MatrixRepresentation G n) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (y : Spec A ⟶ G.X.left) : ρ.specMatrix (Spec.map f ≫ y) = (ρ.specMatrix y).map f := by
  ext r s
  simp only [specMatrix, leftMatrix_comp, Matrix.map_apply]
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]

theorem specMatrix_baseChange (ρ : MatrixRepresentation G n) {R' : CommRingCat.{u}}
    (b : Spec R' ⟶ Spec R) {A : CommRingCat.{u}}
    (y : Spec A ⟶ ((GroupScheme.baseChange b).obj G).X.left) :
    (ρ.baseChange b).specMatrix y = ρ.specMatrix (y ≫ pullback.fst G.X.hom b) := by
  rw [specMatrix, leftMatrix_baseChange]
  rfl

theorem rationalMatrix_eq_specMatrix (ρ : MatrixRepresentation G n)
    (x : Over.mk (𝟙 (Spec R)) ⟶ G.X) :
    (ρ.rationalMatrix x : Matrix n n R) = ρ.specMatrix x.left := by
  ext r s
  rw [rationalMatrix_apply_apply]
  rfl

/-- Restricting an integral section to `Spec A'` maps its matrix entrywise. -/
theorem rationalMatrix_baseChangeSectionHom (ρ : MatrixRepresentation G n)
    {A : CommRingCat.{u}} (f : R ⟶ A) (y : Over.mk (𝟙 (Spec R)) ⟶ G.X) :
    ((ρ.baseChange (Spec.map f)).rationalMatrix (baseChangeSectionHom (Spec.map f) G y) :
        Matrix n n A) = (ρ.rationalMatrix y : Matrix n n R).map f := by
  rw [rationalMatrix_eq_specMatrix, specMatrix_baseChange, baseChangeSectionHom_fst,
    specMatrix_comp, rationalMatrix_eq_specMatrix]

/-- Over `Spec A` viewed over `Spec R` by a ring map, the scalar map is that ring map. -/
theorem ΓSpecIso_scalarMap {A : CommRingCat.{u}} (f : R ⟶ A) (c : R) :
    (Scheme.ΓSpecIso A).hom (scalarMap (Over.mk (Spec.map f)) c) = f c := by
  change (Scheme.ΓSpecIso A).hom ((Spec.map f).appTop ((Scheme.ΓSpecIso R).inv c)) = f c
  rw [← CommRingCat.comp_apply ((Scheme.ΓSpecIso R).inv), ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

end General

section Characters

variable {L : Type u} [Field L] {G : GroupScheme (Spec (CommRingCat.of L))}
  {T : CommGroupScheme (Spec (CommRingCat.of L))} [IsAffineHom T.toGrp.X.hom]
  {n : Type} [Fintype n] [DecidableEq n]

/-- The eigen-equation of a character vector along a morphism `Spec A → T`. -/
theorem specMatrix_mulVec_of_mem_characterSpace (ρ : MatrixRepresentation G n)
    (i : T.toGrp ⟶ G) {θ : rationalCharacters T.toGrp} {w : n → L}
    (hw : w ∈ (ρ.restrict i).characterSpace θ) {A : CommRingCat.{u}}
    (f : CommRingCat.of L ⟶ A) (σ : Spec A ⟶ T.toGrp.X.left)
    (hσ : σ ≫ T.toGrp.X.hom = Spec.map f) :
    ρ.specMatrix (σ ≫ i.hom.hom.left) *ᵥ (fun r => f (w r)) =
      (Scheme.ΓSpecIso A).hom
          (characterEval θ (Over.mk (Spec.map f)) (Over.homMk σ hσ)).val •
        (fun r => f (w r)) := by
  have h := characterSpace_pointMatrix hw (Over.mk (Spec.map f)) (Over.homMk σ hσ)
  rw [pointMatrix_restrict, pointMatrix_eq_leftMatrix] at h
  have hs : ∀ r, f (w r) = (Scheme.ΓSpecIso A).hom (scalarMap (Over.mk (Spec.map f)) (w r)) :=
    fun r => (ΓSpecIso_scalarMap f (w r)).symm
  funext r
  have hr := congrArg (fun z => (Scheme.ΓSpecIso A).hom (z r)) h
  simp only [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul] at hr
  simp only [hs, Pi.smul_apply, smul_eq_mul]
  exact hr

end Characters

end Langlands.GroupScheme.MatrixRepresentation
