import Langlands.Endoscopy.EllipticSL2.Matrix
import Langlands.GroupScheme.SpecialLinearRootGroups
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne
import Mathlib.Algebra.QuadraticAlgebra.BaseChange

/-! # The quadratic norm-one group scheme in SL₂ -/

noncomputable section

universe u

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct QuadraticAlgebra MatrixGroups CategoryTheory.MonObj

namespace Langlands.Endoscopy.EllipticSL2

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section Coefficients

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Scalar extension, allowing the target parameter to be specified by an equality. -/
def mapTorusOfEq (f : R →+* S) {d : R} {d' : S} (h : f d = d') : Torus d →* Torus d' := by
  subst d'
  exact mapTorus f d

theorem mapTorusOfEq_re (f : R →+* S) {d : R} {d' : S} (h : f d = d') (z : Torus d) :
    (mapTorusOfEq f h z).val.val.re = f z.val.val.re := by subst d'; rfl

theorem mapTorusOfEq_im (f : R →+* S) {d : R} {d' : S} (h : f d = d') (z : Torus d) :
    (mapTorusOfEq f h z).val.val.im = f z.val.val.im := by subst d'; rfl

theorem embed_mapTorusOfEq (f : R →+* S) {d : R} {d' : S} (h : f d = d') (z : Torus d) :
    embed d' (mapTorusOfEq f h z) = Matrix.SpecialLinearGroup.map f (embed d z) := by
  subst d'
  exact embed_map f z

/-- Change of coordinates on the norm kernel along a ring isomorphism. -/
def torusEquivOfEq (e : R ≃+* S) {d : R} {d' : S} (h : e d = d') : Torus d ≃* Torus d' where
  toFun := mapTorusOfEq e.toRingHom h
  invFun := mapTorusOfEq e.symm.toRingHom (show e.symm d' = d by rw [← h, e.symm_apply_apply])
  left_inv z := by
    apply Subtype.ext
    apply Units.ext
    ext <;> simp [mapTorusOfEq_re, mapTorusOfEq_im]
  right_inv z := by
    apply Subtype.ext
    apply Units.ext
    ext <;> simp [mapTorusOfEq_re, mapTorusOfEq_im]
  map_mul' := map_mul _

end Coefficients

section Tensor

variable {F : Type u} [CommRing F] (d : F) (R : Type u) [CommRing R] [Algebra F R]

private def vanishingCoeff {a b : R} (h : b = 0) :
    QuadraticAlgebra R a b ≃ₐ[R] Extension a := by
  subst b
  exact AlgEquiv.refl

private theorem vanishingCoeff_apply {a b : R} (h : b = 0) (z : QuadraticAlgebra R a b) :
    vanishingCoeff R h z = ⟨z.re, z.im⟩ := by subst b; rfl

/-- Quadratic coordinates on the tensor algebra in the order used by Weil restriction. -/
def tensorCoordinates : Extension d ⊗[F] R ≃+* Extension (algebraMap F R d) :=
  (Algebra.TensorProduct.comm F (Extension d) R).toRingEquiv.trans
    ((QuadraticAlgebra.baseChangeEquiv R d 0).trans
      (vanishingCoeff R (map_zero (algebraMap F R)))).toRingEquiv

theorem tensorCoordinates_expand (a b : R) :
    tensorCoordinates d R (1 ⊗ₜ[F] a + ω ⊗ₜ[F] b) = ⟨a, b⟩ := by
  ext <;> simp [tensorCoordinates, vanishingCoeff_apply, QuadraticAlgebra.mapRingHom]

theorem tensor_expand (x : Extension d ⊗[F] R) :
    x = 1 ⊗ₜ[F] (tensorCoordinates d R x).re + ω ⊗ₜ[F] (tensorCoordinates d R x).im := by
  apply (tensorCoordinates d R).injective
  rw [tensorCoordinates_expand]

theorem norm_tensorCoordinates (x : Extension d ⊗[F] R) :
    Algebra.norm R (tensorCoordinates d R x) = Langlands.Algebra.tensorNorm F (Extension d) R x :=
  Algebra.norm_eq_of_algEquiv ((QuadraticAlgebra.baseChangeEquiv R d 0).trans
    (vanishingCoeff R (map_zero (algebraMap F R)))) (Algebra.TensorProduct.comm F (Extension d) R x)

/-- Tensor units of determinant norm one are the quadratic norm-one units over `R`. -/
def tensorTorusEquiv : (Langlands.Algebra.tensorNormUnits F (Extension d) R).ker ≃*
    Torus (algebraMap F R d) :=
  WeilGm.kernelModelEquiv _ _ (Units.mapEquiv (tensorCoordinates d R).toMulEquiv)
    (MulEquiv.refl _) (fun x => Units.ext (norm_tensorCoordinates d R x.val).symm)

variable {R} {S : Type u} [CommRing S] [Algebra F S]

theorem tensorTorusEquiv_naturality (f : R →ₐ[F] S)
    (x : (Langlands.Algebra.tensorNormUnits F (Extension d) R).ker)
    (y : (Langlands.Algebra.tensorNormUnits F (Extension d) S).ker)
    (hy : y.val.val = Algebra.TensorProduct.lTensor (S := Extension d) (Extension d) f x.val.val) :
    tensorTorusEquiv d S y = mapTorusOfEq f.toRingHom (f.commutes d) (tensorTorusEquiv d R x) := by
  have h : tensorCoordinates d S y.val.val =
      ⟨f (tensorCoordinates d R x.val.val).re, f (tensorCoordinates d R x.val.val).im⟩ := by
    rw [hy]
    conv => lhs; rw [tensor_expand d R x.val.val]
    rw [map_add]
    simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, tensorCoordinates_expand]
  apply Subtype.ext
  apply Units.ext
  apply QuadraticAlgebra.ext
  · rw [mapTorusOfEq_re]
    exact congrArg QuadraticAlgebra.re h
  · rw [mapTorusOfEq_im]
    exact congrArg QuadraticAlgebra.im h

end Tensor

section Scheme

variable {F : Type u} [CommRing F] (d : F)

local notation "A" => CommRingCat.of F

/-- The actual kernel of the Weil norm, with its commutative group law. -/
abbrev schemeTorus := WeilGm.normOneCommGroupScheme A (Extension d)

/-- The global functions of a test, with the algebra structure given by its structure map. -/
abbrev testRing (X : Over (Spec A)) := ((algΓ A).obj X).unop

/-- Natural quadratic coordinates on all relative points of the norm kernel. -/
def schemePointsEquiv (X : Over (Spec A)) :
    (X ⟶ (schemeTorus d).X) ≃* Torus (algebraMap F (testRing X) d) :=
  (WeilGm.normOnePointsEquiv A (Extension d) X).trans (tensorTorusEquiv d (testRing X))

theorem schemePointsEquiv_expand (X : Over (Spec A)) (x : X ⟶ (schemeTorus d).X) :
    (WeilGm.normOnePointsEquiv A (Extension d) X x).val.val =
      1 ⊗ₜ[F] (schemePointsEquiv d X x).val.val.re + ω ⊗ₜ[F] (schemePointsEquiv d X x).val.val.im :=
  tensor_expand d (testRing X) _

theorem schemePointsEquiv_naturality {X Y : Over (Spec A)} (f : Y ⟶ X)
    (x : X ⟶ (schemeTorus d).X) :
    schemePointsEquiv d Y (f ≫ x) =
      mapTorusOfEq ((algΓ A).map f).unop.hom.toRingHom
        (((algΓ A).map f).unop.hom.commutes d) (schemePointsEquiv d X x) := by
  simp only [schemePointsEquiv, MulEquiv.trans_apply]
  apply tensorTorusEquiv_naturality
  exact congrArg (fun z => z.val.val) (WeilGm.normOnePointsEquiv_naturality A (Extension d) f x)

private def pointMap (X : Over (Spec A)) :
    (X ⟶ (schemeTorus d).X) →* (X ⟶ (SpecialLinear.groupScheme (Fin 2) A).X) :=
  (SpecialLinear.pointsEquiv (Fin 2) A X).symm.toMonoidHom.comp
    ((embed (algebraMap F (testRing X) d)).comp (schemePointsEquiv d X).toMonoidHom)

private theorem pointMap_formula (X : Over (Spec A)) (x : X ⟶ (schemeTorus d).X) :
    SpecialLinear.pointsEquiv (Fin 2) A X (pointMap d X x) =
      embed (algebraMap F (testRing X) d) (schemePointsEquiv d X x) :=
  MulEquiv.apply_symm_apply _ _

private theorem pointMap_naturality {X Y : Over (Spec A)} (f : Y ⟶ X)
    (x : X ⟶ (schemeTorus d).X) : pointMap d Y (f ≫ x) = f ≫ pointMap d X x := by
  apply (SpecialLinear.pointsEquiv (Fin 2) A Y).injective
  rw [pointMap_formula, SpecialLinear.pointsEquiv_naturality, pointMap_formula,
    schemePointsEquiv_naturality, embed_mapTorusOfEq]
  rfl

/-- Multiplication on the quadratic algebra in the ordered basis `(η, 1)`. -/
def schemeEmbed : (schemeTorus d).toGrp ⟶ SpecialLinear.groupScheme (Fin 2) A :=
  homOfPoints (pointMap d) (pointMap_naturality d)

theorem pointsEquiv_schemeEmbed (X : Over (Spec A)) (x : X ⟶ (schemeTorus d).X) :
    SpecialLinear.pointsEquiv (Fin 2) A X (x ≫ (schemeEmbed d).hom.hom) =
      embed (algebraMap F (testRing X) d) (schemePointsEquiv d X x) := by
  rw [schemeEmbed, comp_homOfPoints, pointMap_formula]

theorem schemeEmbed_matrix (X : Over (Spec A)) (x : X ⟶ (schemeTorus d).X)
    (a b : testRing X) (hx : (WeilGm.normOnePointsEquiv A (Extension d) X x).val.val =
      1 ⊗ₜ[F] a + ω ⊗ₜ[F] b) :
    (SpecialLinear.pointsEquiv (Fin 2) A X (x ≫ (schemeEmbed d).hom.hom)).val =
      !![a, b; algebraMap F (testRing X) d * b, a] := by
  have h : (schemePointsEquiv d X x).val.val = ⟨a, b⟩ := by
    change tensorCoordinates d (testRing X) (WeilGm.normOnePointsEquiv A (Extension d) X x).val.val = _
    rw [hx, tensorCoordinates_expand]
  rw [pointsEquiv_schemeEmbed, embed_val, h, matrix_apply]

/-- The first row recovers the point over every test. -/
theorem mono_schemeEmbed : Mono (schemeEmbed d).hom.hom := by
  constructor
  intro X x y h
  apply (schemePointsEquiv d X).injective
  apply embed_injective
  rw [← pointsEquiv_schemeEmbed, ← pointsEquiv_schemeEmbed, h]

/-- Quadratic coordinates of the norm kernel directly over a test algebra. -/
def affineTorusEquiv (R : CommAlgCat A) :
    ((algSpec A).obj (op R) ⟶ (schemeTorus d).X) ≃* Torus (algebraMap F R d) :=
  (schemePointsEquiv d _).trans (torusEquivOfEq (Corepresented.affineSectionsAlgEquiv R).toRingEquiv
    ((Corepresented.affineSectionsAlgEquiv R).commutes d))

theorem affinePointsEquiv_schemeEmbed (R : CommAlgCat A)
    (x : (algSpec A).obj (op R) ⟶ (schemeTorus d).X) :
    SpecialLinear.affinePointsEquiv (Fin 2) A R (x ≫ (schemeEmbed d).hom.hom) =
      embed (algebraMap F R d) (affineTorusEquiv d R x) := by
  have hc := Corepresented.map_affineSectionsIso_pointsEquiv (SpecialLinear.functor (Fin 2) A)
    (SpecialLinear.corepresentableBy (Fin 2) A) R (x ≫ (schemeEmbed d).hom.hom)
  refine hc.symm.trans ?_
  change Matrix.SpecialLinearGroup.map (Corepresented.affineSectionsAlgEquiv R).toRingEquiv.toRingHom
    (SpecialLinear.pointsEquiv (Fin 2) A _ (x ≫ (schemeEmbed d).hom.hom)) = _
  rw [pointsEquiv_schemeEmbed]
  exact (embed_mapTorusOfEq _ ((Corepresented.affineSectionsAlgEquiv R).commutes d) _).symm

private theorem affineMatrix_naturality {R S : CommAlgCat A} (f : R ⟶ S)
    (y : (algSpec A).obj (op R) ⟶ (SpecialLinear.groupScheme (Fin 2) A).X) :
    SpecialLinear.affinePointsEquiv (Fin 2) A S ((algSpec A).map f.op ≫ y) =
      Matrix.SpecialLinearGroup.map f.hom.toRingHom (SpecialLinear.affinePointsEquiv (Fin 2) A R y) :=
  Corepresented.affinePointsEquiv_naturality (SpecialLinear.functor (Fin 2) A)
    (SpecialLinear.corepresentableBy (Fin 2) A) f y

/-- Pullback by a morphism of affine tests is scalar extension on quadratic units. -/
theorem affineTorusEquiv_naturality {R S : CommAlgCat A} (f : R ⟶ S)
    (x : (algSpec A).obj (op R) ⟶ (schemeTorus d).X) :
    affineTorusEquiv d S ((algSpec A).map f.op ≫ x) =
      mapTorusOfEq f.hom.toRingHom (f.hom.commutes d) (affineTorusEquiv d R x) := by
  apply embed_injective
  rw [embed_mapTorusOfEq, ← affinePointsEquiv_schemeEmbed, ← affinePointsEquiv_schemeEmbed,
    Category.assoc, affineMatrix_naturality]

private theorem baseCoeff :
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
      (algebraMap F (testRing (Over.mk (𝟙 (Spec A)))) d) = d := by
  change (Scheme.ΓSpecIso A).hom ((𝟙 (Spec A) : Spec A ⟶ Spec A).appTop ((Scheme.ΓSpecIso A).inv d)) = d
  simp

/-- Over the base, evaluate the two global functions by `Γ(Spec F) ≃ F`. -/
def rationalTorusEquiv : rationalPoints (schemeTorus d).toGrp ≃* Torus d :=
  (schemePointsEquiv d (Over.mk (𝟙 (Spec A)))).trans
    (torusEquivOfEq (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv (baseCoeff d))

theorem rationalMatrixEquiv_schemeEmbed (x : rationalPoints (schemeTorus d).toGrp) :
    SpecialLinear.Root.rationalMatrixEquiv F (rationalPoints.map (schemeEmbed d) x) =
      embed d (rationalTorusEquiv d x) := by
  change Matrix.SpecialLinearGroup.map (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.toRingHom
    (SpecialLinear.pointsEquiv (Fin 2) A _ (x ≫ (schemeEmbed d).hom.hom)) = _
  rw [pointsEquiv_schemeEmbed]
  exact (embed_mapTorusOfEq _ (baseCoeff d) _).symm

/-- The section of SL₂ attached to a rational quadratic norm-one unit. -/
def rationalSection (z : Torus d) : 𝟙_ (Over (Spec A)) ⟶ (SpecialLinear.groupScheme (Fin 2) A).X :=
  rationalPoints.map (schemeEmbed d) ((rationalTorusEquiv d).symm z)

theorem rationalMatrixEquiv_rationalSection (z : Torus d) :
    SpecialLinear.Root.rationalMatrixEquiv F (rationalSection d z) = embed d z := by
  rw [rationalSection, rationalMatrixEquiv_schemeEmbed, MulEquiv.apply_symm_apply]

/-- The pullback of a rational image is the scalar extension of its matrix. -/
theorem pointsEquiv_rationalSection (X : Over (Spec A)) (z : Torus d) :
    SpecialLinear.pointsEquiv (Fin 2) A X (toUnit X ≫ rationalSection d z) =
      embed (algebraMap F (testRing X) d) (mapTorus (algebraMap F (testRing X)) d z) := by
  rw [SpecialLinear.pointsEquiv_naturality, embed_map, ← rationalMatrixEquiv_rationalSection d z]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  let t := SpecialLinear.pointsEquiv (Fin 2) A (Over.mk (𝟙 (Spec A))) (rationalSection d z) i j
  change X.hom.appTop t = X.hom.appTop ((Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom t))
  rw [Iso.hom_inv_id_apply]

end Scheme

end Langlands.Endoscopy.EllipticSL2
