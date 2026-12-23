import Langlands.Endoscopy.Classification.AubertPinned
import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.AffineWeilRestrictionTopology

/-! # Coefficient involution on a restriction of scalars of GL -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Matrix
namespace Langlands.Endoscopy.Classification.PrincipalCuts.RestrictedGL
open Langlands.GroupScheme BaseChange
universe b
variable (n : ℕ) {F E : Type b} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E)

/-- Apply the coefficient automorphism on the first tensor factor. -/
def coeff (T : Type b) [CommRing T] [Algebra F T] : E ⊗[F] T ≃ₐ[F] E ⊗[F] T :=
  Algebra.TensorProduct.congr σ (1 : T ≃ₐ[F] T)

private theorem coeff_natural {T U : Type b} [CommRing T] [CommRing U] [Algebra F T] [Algebra F U]
    (f : T →ₐ[F] U) (x : E ⊗[F] T) :
    coeff σ U (Algebra.TensorProduct.lTensor (S := E) E f x) =
      Algebra.TensorProduct.lTensor (S := E) E f (coeff σ T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]

private theorem coeff_twice (hσ : σ * σ = 1)
    {T : Type b} [CommRing T] [Algebra F T] (x : E ⊗[F] T) :
    coeff σ T (coeff σ T x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    change (σ * σ) a ⊗ₜ[F] t = a ⊗ₜ[F] t
    rw [hσ]; rfl
  | add _ _ h k => rw [map_add, map_add, h, k]

private theorem coeff_rid (x : E ⊗[F] F) :
    Algebra.TensorProduct.rid F E E (coeff σ F x) = σ (Algebra.TensorProduct.rid F E E x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    change Algebra.TensorProduct.rid F E E (σ a ⊗ₜ[F] t) = _
    simp [Algebra.TensorProduct.rid_tmul]
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]

abbrev tensorMatrix (T : Type b) [CommRing T] [Algebra F T] :=
  GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
    (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T))

def act (T : Type b) [CommRing T] [Algebra F T] :=
  let c := tensorMatrix (E := E) (F := F) n T
  c.trans ((GroupScheme.GeneralLinear.glRingEquiv (coeff σ T).toRingEquiv).trans c.symm)

private theorem act_apply (T : Type b) [CommRing T] [Algebra F T]
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T))) :
    tensorMatrix (F := F) (E := E) n T (act n σ T x) =
      Matrix.GeneralLinearGroup.map (coeff σ T).toRingEquiv.toRingHom (tensorMatrix (F := F) (E := E) n T x) := by
  unfold act
  dsimp only [MulEquiv.trans_apply]
  rw [MulEquiv.apply_symm_apply, GroupScheme.GeneralLinear.glRingEquiv_eq_map]

set_option maxHeartbeats 900000 in
private theorem tensorMatrix_map {T U : Type b} [CommRing T] [CommRing U]
    [Algebra F T] [Algebra F U] (f : T →ₐ[F] U)
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T))) :
    tensorMatrix (F := F) (E := E) n U ((SplitGL.scheme n E).affinePointMap
      (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := E) E f)) x) =
    Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.lTensor (S := E) E f).toRingHom
      (tensorMatrix (F := F) (E := E) n T x) :=
  GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin n) (R := CommRingCat.of E)
    (S := CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T)) (T := CommAlgCat.of (CommRingCat.of E) (E ⊗[F] U))
    (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := E) E f)) x

set_option maxHeartbeats 900000 in
private theorem act_natural {T U : Type b} [CommRing T] [CommRing U]
    [Algebra F T] [Algebra F U] (f : T →ₐ[F] U)
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T))) :
    act n σ U ((SplitGL.scheme n E).affinePointMap
        (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := E) E f)) x) =
      (SplitGL.scheme n E).affinePointMap
        (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := E) E f)) (act n σ T x) := by
  apply (tensorMatrix (E := E) (F := F) n U).injective
  refine (act_apply n σ U _).trans ?_
  refine (congrArg (Matrix.GeneralLinearGroup.map (coeff σ U).toRingEquiv.toRingHom)
    (tensorMatrix_map n (E := E) f x)).trans ?_
  refine Eq.trans ?_ (tensorMatrix_map n (E := E) f (act n σ T x)).symm
  refine Eq.trans ?_ (congrArg (Matrix.GeneralLinearGroup.map
    (Algebra.TensorProduct.lTensor (S := E) E f).toRingHom) (act_apply n σ T x)).symm
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact coeff_natural σ f ((tensorMatrix (E := E) (F := F) n T x).val i j)

set_option maxHeartbeats 900000 in
/-- Coefficient action on the functor of tensor-valued GL points. -/
def action : AffineWeil.pointFunctor F E (SplitGL.scheme n E) ⟶
    AffineWeil.pointFunctor F E (SplitGL.scheme n E) where
  app T := GrpCat.ofHom (act n σ T).toMonoidHom
  naturality := by
    intro T U f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact act_natural n σ (T := T) (U := U) f.hom x

variable [Module.Finite F E]

/-- Restriction to the base of the split general linear group over the extension. -/
abbrev scheme (n : ℕ) (F E : Type b) [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] :=
  AffineWeil.groupScheme F E (SplitGL.scheme n E)

/-- The group-scheme map representing the action on coefficients. -/
def hom : scheme n F E ⟶ scheme n F E :=
  Corepresented.groupSchemeMap (AffineWeil.corepresentableBy F E (SplitGL.scheme n E))
    (AffineWeil.corepresentableBy F E (SplitGL.scheme n E)) (action n σ)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem hom_points (T : Type b) [CommRing T] [Algebra F T]
    (x : (scheme n F E).affinePoints (CommAlgCat.of (CommRingCat.of F) T)) :
    AffineWeil.pointsEquiv F E (SplitGL.scheme n E) T (x ≫ (hom n σ).hom.hom) =
      act n σ T (AffineWeil.pointsEquiv F E (SplitGL.scheme n E) T x) :=
  Corepresented.groupSchemeMap_affinePoints (S := CommAlgCat.of (CommRingCat.of F) T)
    (AffineWeil.corepresentableBy F E (SplitGL.scheme n E))
    (AffineWeil.corepresentableBy F E (SplitGL.scheme n E)) (action n σ) x

omit [Module.Finite F E] in
private theorem act_twice (hσ : σ * σ = 1) (T : Type b) [CommRing T] [Algebra F T]
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] T))) :
    act n σ T (act n σ T x) = x := by
  apply (tensorMatrix (E := E) (F := F) n T).injective
  rw [act_apply, act_apply]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact coeff_twice σ hσ ((tensorMatrix (E := E) (F := F) n T x).val i j)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem hom_twice (hσ : σ * σ = 1) : hom n σ ≫ hom n σ = 𝟙 (scheme n F E) := by
  apply AffineWeil.hom_ext F E (G := SplitGL.scheme n E) (H := SplitGL.scheme n E)
  intro T x
  apply (AffineWeil.pointsEquiv F E (SplitGL.scheme n E) T).injective
  change AffineWeil.pointsEquiv F E (SplitGL.scheme n E) T
      (x ≫ (hom n σ).hom.hom ≫ (hom n σ).hom.hom) =
    AffineWeil.pointsEquiv F E (SplitGL.scheme n E) T (x ≫ 𝟙 (scheme n F E).X)
  rw [← Category.assoc, Category.comp_id, hom_points, hom_points, act_twice n σ hσ]

/-- The coefficient involution of the restricted group. -/
def iso (hσ : σ * σ = 1) : scheme n F E ≅ scheme n F E where
  hom := hom n σ
  inv := hom n σ
  hom_inv_id := hom_twice n σ hσ
  inv_hom_id := hom_twice n σ hσ

/-- The matrix of a base point after undoing restriction of scalars. -/
abbrev baseMatrix (n : ℕ) (F E : Type b) [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] :=
  (AffineWeil.basePointsEquiv F E (SplitGL.scheme n E)).trans
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
      (CommAlgCat.of (CommRingCat.of E) E))

set_option maxHeartbeats 900000 in
omit [Module.Finite F E] in
private theorem matrix_unit
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] F))) :
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
      (CommAlgCat.of (CommRingCat.of E) E) (AffineWeil.tensorUnitPointsEquiv F E
        (SplitGL.scheme n E) x) =
      Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.rid F E E).toRingEquiv.toRingHom
        (tensorMatrix (E := E) (F := F) n F x) :=
  GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin n) (R := CommRingCat.of E)
    (S := CommAlgCat.of (CommRingCat.of E) (E ⊗[F] F)) (T := CommAlgCat.of (CommRingCat.of E) E)
    (CommAlgCat.ofHom (Algebra.TensorProduct.rid F E E).toAlgHom) x

set_option maxHeartbeats 900000 in
omit [Module.Finite F E] in
private theorem unit_act
    (x : (SplitGL.scheme n E).affinePoints (CommAlgCat.of (CommRingCat.of E) (E ⊗[F] F))) :
    let c := (AffineWeil.tensorUnitPointsEquiv F E (SplitGL.scheme n E)).trans
      (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
        (CommAlgCat.of (CommRingCat.of E) E))
    c (act n σ F x) = Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (c x) := by
  refine (matrix_unit n (F := F) (E := E) (act n σ F x)).trans ?_
  refine Eq.trans ?_ (congrArg (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom)
    (matrix_unit n (F := F) (E := E) x)).symm
  refine (congrArg (Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.rid F E E).toRingEquiv.toRingHom)
    (act_apply n σ F x)).trans ?_
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact coeff_rid σ ((tensorMatrix (E := E) (F := F) n F x).val i j)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
/-- The represented homomorphism applies the field automorphism entry by entry. -/
theorem baseMatrix_hom (x : (scheme n F E).affinePoints (CommAlgCat.of (CommRingCat.of F) F)) :
    baseMatrix n F E (x ≫ (hom n σ).hom.hom) =
      Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (baseMatrix n F E x) :=
  (congrArg ((AffineWeil.tensorUnitPointsEquiv F E (SplitGL.scheme n E)).trans
    (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
      (CommAlgCat.of (CommRingCat.of E) E))) (hom_points n σ F x)).trans
    (unit_act n σ (AffineWeil.pointsEquiv F E (SplitGL.scheme n E) F x))

end Langlands.Endoscopy.Classification.PrincipalCuts.RestrictedGL
