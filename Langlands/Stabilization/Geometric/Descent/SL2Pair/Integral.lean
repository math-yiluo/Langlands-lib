import Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Reductive.RelativeProducts
import Langlands.GroupScheme.IntegralModel.CoefficientPoints
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # The integral product model and its distinguished sections -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Coordinates

variable (R : Type u) [CommRing R]

theorem group_reductive : IsReductive (group R) :=
  (SpecialLinear.isReductive (Fin 2) 0 (CommRingCat.of R)).tensor
    (SpecialLinear.isReductive (Fin 2) 0 (CommRingCat.of R))

/-- The two matrices of sections over any relative test scheme. -/
def testMatrices (T : Over (Spec (CommRingCat.of R))) :
    (T ⟶ (group R).X) ≃* SL(2, Γ(T.left, ⊤)) × SL(2, Γ(T.left, ⊤)) :=
  (productPointsEquiv (factor R) (factor R) T).trans
    ((SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of R) T).prodCongr
      (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of R) T))

theorem testMatrices_naturality {T T' : Over (Spec (CommRingCat.of R))}
    (a : T' ⟶ T) (x : T ⟶ (group R).X) :
    testMatrices R T' (a ≫ x) =
      Prod.map (Matrix.SpecialLinearGroup.map a.left.appTop.hom)
        (Matrix.SpecialLinearGroup.map a.left.appTop.hom) (testMatrices R T x) := by
  simp only [testMatrices, MulEquiv.trans_apply, productPointsEquiv_naturality]
  exact Prod.ext (SpecialLinear.pointsEquiv_naturality a _)
    (SpecialLinear.pointsEquiv_naturality a _)

variable (A : Type u) [CommRing A] [Algebra R A]

/-- Change of coefficient ring preserves the two matrices on every test. -/
def changePoints (T : Over (Spec (CommRingCat.of A))) :
    (T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R A)).obj (group R)).X) ≃*
      (T ⟶ (group A).X) :=
  ((baseChangePointsEquiv (Spec.algebraMap R A) (group R) T).trans
    (testMatrices R ((Over.map (Spec.algebraMap R A)).obj T))).trans (testMatrices A T).symm

theorem changePoints_naturality {T T' : Over (Spec (CommRingCat.of A))}
    (a : T' ⟶ T) (x : T ⟶ ((GroupScheme.baseChange (Spec.algebraMap R A)).obj (group R)).X) :
    changePoints R A T' (a ≫ x) = a ≫ changePoints R A T x := by
  apply (testMatrices A T').injective
  simp only [changePoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    baseChangePointsEquiv_naturality, testMatrices_naturality]
  rfl

/-- The canonical change of base for the product model. -/
def changeIso :
    (GroupScheme.baseChange (Spec.algebraMap R A)).obj (group R) ≅ group A :=
  isoOfPoints (changePoints R A) (changePoints_naturality R A)

/-- Scalar extension of a section followed by the model comparison. -/
def changeSection : rationalPoints (group R) →* rationalPoints (group A) :=
  (rationalPoints.map (changeIso R A).hom).comp
    (baseChangeSectionHom (Spec.algebraMap R A) (group R))

theorem changeSection_matrices (x : rationalPoints (group R)) :
    testMatrices A _ (changeSection R A x) =
      Prod.map (Matrix.SpecialLinearGroup.map (Spec.algebraMap R A).appTop.hom)
        (Matrix.SpecialLinearGroup.map (Spec.algebraMap R A).appTop.hom) (testMatrices R _ x) := by
  let a : (Over.map (Spec.algebraMap R A)).obj (Over.mk (𝟙 _)) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (Spec.algebraMap R A) (by simp)
  have h : baseChangePointsEquiv (Spec.algebraMap R A) (group R) _
      (baseChangeSectionHom (Spec.algebraMap R A) (group R) x) = a ≫ x := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, baseChangeSectionHom_fst]
    rfl
  rw [changeSection, MonoidHom.comp_apply, rationalPoints.map_apply, changeIso,
    comp_isoOfPoints_hom, changePoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.trans_apply, h, testMatrices_naturality]
  rfl

theorem coordinates_changeSection (x : rationalPoints (group R)) :
    coordinates A (changeSection R A x) =
      Prod.map (Matrix.SpecialLinearGroup.map (algebraMap R A))
        (Matrix.SpecialLinearGroup.map (algebraMap R A)) (coordinates R x) := by
  let e := fun (B : Type u) [CommRing B] =>
    matrixRingEquiv (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv
  change Prod.map (e A) (e A) (testMatrices A _ (changeSection R A x)) =
    Prod.map _ _ (Prod.map (e R) (e R) (testMatrices R _ x))
  rw [changeSection_matrices]
  have he (y : SL(2, Γ(Spec (CommRingCat.of R), ⊤))) :
      e A (Matrix.SpecialLinearGroup.map (Spec.algebraMap R A).appTop.hom y) =
        Matrix.SpecialLinearGroup.map (algebraMap R A) (e R y) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap R A))) (y i j)
  exact Prod.ext (he _) (he _)

theorem map_rotation : Matrix.SpecialLinearGroup.map (algebraMap R A) (rotation R) = rotation A := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change algebraMap R A (rotation R i j) = rotation A i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

theorem map_shear : Matrix.SpecialLinearGroup.map (algebraMap R A) (shear R) = shear A := by
  rw [shear, map_transvection, map_one, shear]

theorem changeSection_c : changeSection R A (c R) = c A := by
  apply (coordinates A).injective
  rw [coordinates_changeSection, c, c, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact Prod.ext (map_rotation R A) (map_one _)

theorem changeSection_u : changeSection R A (u R) = u A := by
  apply (coordinates A).injective
  rw [coordinates_changeSection, u, u, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact Prod.ext (map_one _) (map_shear R A)

theorem changeSection_gamma : changeSection R A (gamma R) = gamma A := by
  apply (coordinates A).injective
  rw [coordinates_changeSection, gamma, gamma, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact Prod.ext (map_rotation R A) (map_shear R A)

end Coordinates

section Integral

variable (F L R : Type u) [Field F] [Field L] [Algebra F L]
  [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]

/-- The split product over `R`, identified generically with the base change
of the group over `F` by their common matrix coordinates over `L`. -/
def integralModel : IntegralModel R L (baseChanged F L (group F)) := by
  letI := (group_reductive R).smooth
  exact {
    group := group R
    affine := (group_reductive R).isAffineHom
    genericIso := changeIso R L ≪≫ (changeIso F L).symm }

theorem integralModel_reductive : IsReductive (integralModel F L R).group :=
  group_reductive R

/-- Two sections with matching matrices over the common field have the
same generic point in the actual pullback. -/
theorem integralPointMap_eq (x : rationalPoints (group R)) (y : rationalPoints (group F))
    (h : changeSection R L x = changeSection F L y) :
    (integralModel F L R).integralPointMap x = rationalExtend F L (group F) y := by
  rw [rationalExtend_eq_baseChangeSectionHom]
  change baseChangeSectionHom (Spec.algebraMap R L) (group R) x ≫
      ((changeIso R L).hom.hom.hom ≫ (changeIso F L).inv.hom.hom) = _
  rw [← Category.assoc]
  change changeSection R L x ≫ (changeIso F L).inv.hom.hom = _
  rw [h]
  change (baseChangeSectionHom (Spec.algebraMap F L) (group F) y ≫
      (changeIso F L).hom.hom.hom) ≫ (changeIso F L).inv.hom.hom = _
  rw [Category.assoc]
  have he := congrArg (fun f => f.hom.hom) (changeIso F L).hom_inv_id
  change (changeIso F L).hom.hom.hom ≫ (changeIso F L).inv.hom.hom = 𝟙 _ at he
  rw [he, Category.comp_id]

theorem integralPointMap_c :
    (integralModel F L R).integralPointMap (c R) = rationalExtend F L (group F) (c F) :=
  integralPointMap_eq F L R _ _ ((changeSection_c R L).trans (changeSection_c F L).symm)

theorem integralPointMap_u :
    (integralModel F L R).integralPointMap (u R) = rationalExtend F L (group F) (u F) :=
  integralPointMap_eq F L R _ _ ((changeSection_u R L).trans (changeSection_u F L).symm)

theorem integralPointMap_gamma :
    (integralModel F L R).integralPointMap (gamma R) = rationalExtend F L (group F) (gamma F) :=
  integralPointMap_eq F L R _ _ ((changeSection_gamma R L).trans (changeSection_gamma F L).symm)

/-- The subgroup in coefficient points determined by the split product model. -/
def level : Subgroup ((group F).affinePoints (CommAlgCat.of F L)) :=
  (integralModel F L R).coefficientIntegralPoints F L

theorem mem_level (x : rationalPoints (group R)) (y : rationalPoints (group F))
    (h : (integralModel F L R).integralPointMap x = rationalExtend F L (group F) y) :
    GaloisPoint.extend F L (group F) (rationalCoeffEquiv F (group F) y) ∈ level F L R := by
  exact ⟨x, (congrArg (baseChangeCoeffEquiv F L (group F)) h).trans
    (baseChangeCoeffEquiv_rationalExtend F L (group F) y)⟩

theorem c_mem_level :
    GaloisPoint.extend F L (group F) (rationalCoeffEquiv F (group F) (c F)) ∈ level F L R :=
  mem_level F L R _ _ (integralPointMap_c F L R)

theorem u_mem_level :
    GaloisPoint.extend F L (group F) (rationalCoeffEquiv F (group F) (u F)) ∈ level F L R :=
  mem_level F L R _ _ (integralPointMap_u F L R)

theorem gamma_mem_level :
    GaloisPoint.extend F L (group F) (rationalCoeffEquiv F (group F) (gamma F)) ∈ level F L R :=
  mem_level F L R _ _ (integralPointMap_gamma F L R)

end Integral

end Langlands.Stabilization.Geometric.Descent.SL2Pair
