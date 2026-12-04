import Langlands.GroupScheme.Examples.SU3RootUnitaryWeilCongruence
import Langlands.GroupScheme.AffineWeilBilinear
import Langlands.GroupScheme.IntegralModel.CongruenceLieCurveEvaluation

/-! # Linear curves in the integral coordinates of restricted unitary charts -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.SU3Root.IntegralChart

open BilinearCoordinate

attribute [local instance] canonicalWeilPoints_unitaryAffine canonicalWeilPoints_unitaryFinite
  canonicalWeilPoints_modelSmooth

variable {A F O K L : Type u}
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {I : Type u} [Fintype I] (C : IntegralChart O K L I)

local instance : IsAffineHom C.group.X.hom :=
  BilinearCoordinate.isAffineHom (CommRingCat.of O) C.coeff

local instance : IsAffine C.group.X.left := isAffine_of_isAffineHom C.group.X.hom

local instance : LocallyOfFiniteType C.group.X.hom :=
  BilinearCoordinate.locallyOfFiniteType (CommRingCat.of O) C.coeff

private theorem affineCoordinates_section (x : C.model.integralSections) :
    Corepresented.affinePointsEquiv (BilinearCoordinate.functor (CommRingCat.of O) C.coeff)
      (BilinearCoordinate.corepresentableBy (CommRingCat.of O) C.coeff)
      (CommAlgCat.of (CommRingCat.of O) O) (AffineWeil.sectionsCoeffEquiv O C.group x) =
        ⟨(C.integralCoordinatesEquiv x).vec, (C.integralCoordinatesEquiv x).scalar⟩ := by
  let R := CommRingCat.of O
  let T := CommAlgCat.of R O
  let e := Corepresented.affineSectionsIso T
  let f := (ringTestSelfIso O).hom
  have hf : AffineWeil.sectionsCoeffEquiv O C.group x = f ≫ x := by
    apply Over.OverMorphism.ext
    rw [AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]
    exact (Category.id_comp _).symm
  rw [← Corepresented.map_affineSectionsIso_pointsEquiv, hf]
  change (BilinearCoordinate.functor R C.coeff).map e.hom
    (BilinearCoordinate.pointsEquiv R C.coeff _ (f ≫ x)) = _
  rw [BilinearCoordinate.pointsEquiv_naturality]
  have hcomp : e.hom.hom.comp (((algΓ R).map f).unop.hom) =
      (identitySectionsEquiv R).toAlgHom := by
    let g := identitySectionsEquiv R
    have heq : (e.hom.hom.comp (((algΓ R).map f).unop.hom)).comp g.symm.toAlgHom =
        g.toAlgHom.comp g.symm.toAlgHom := Subsingleton.elim _ _
    exact (AlgHom.cancel_right g.symm.surjective).mp heq
  apply Coordinates.ext
  · funext i
    exact DFunLike.congr_fun hcomp _
  · exact DFunLike.congr_fun hcomp _

variable (A F) in
/-- The curve with tensor coordinates `αᵢ ⊗ X` and `β ⊗ X` in the canonical
restriction of a unitary chart. -/
def linearCurve (α : I → O) (β : O) :
    Lie.AffinePoints (C.canonicalWeilModel A F O K L).group A[X] :=
  (AffineWeil.pointsEquiv A O C.group A[X]).symm
    ((AffineWeilBilinear.affineCoordinates A O C.coeff (CommAlgCat.of (CommRingCat.of A) A[X])).symm
      ⟨fun i => α i ⊗ₜ[A] X, β ⊗ₜ[A] X⟩)

variable (A F) in
/-- Evaluation at `c` scales every integral coordinate by `c`. -/
theorem linearCurve_eval (α : I → O) (β : O) (c : A) :
    Lie.affineMap (C.canonicalWeilModel A F O K L).group (aeval c) (C.linearCurve A F α β) =
      AffineWeil.sectionsCoeffEquiv A (C.canonicalWeilModel A F O K L).group
        ((C.canonicalWeilIntegralCoordinatesEquiv A F O K L).symm
          ⟨fun i => c • α i, c • β⟩) := by
  let Y := C.group
  let P := C.canonicalWeilModel A F O K L
  let x := (C.canonicalWeilIntegralCoordinatesEquiv A F O K L).symm
    ⟨fun i => c • α i, c • β⟩
  let y := IntegralModel.AffineWeilGeneric.modelSectionsEquiv A F O K C.model x
  let T := CommAlgCat.of (CommRingCat.of O) O
  let e := Corepresented.affinePointsEquiv
    (BilinearCoordinate.functor (CommRingCat.of O) C.coeff)
    (BilinearCoordinate.corepresentableBy (CommRingCat.of O) C.coeff) T
  let p := C.linearCurve A F α β
  have hsection : AffineWeil.basePointsEquiv A O Y (AffineWeil.sectionsCoeffEquiv A P.group x) =
      AffineWeil.sectionsCoeffEquiv O Y y :=
    (MulEquiv.apply_symm_apply (AffineWeil.sectionsCoeffEquiv O Y) _).symm
  have hcoord : C.integralCoordinatesEquiv y = ⟨fun i => c • α i, c • β⟩ :=
    MulEquiv.apply_symm_apply (C.canonicalWeilIntegralCoordinatesEquiv A F O K L) _
  apply (AffineWeil.basePointsEquiv A O Y).injective
  apply e.injective
  change e (AffineWeil.basePointsEquiv A O Y (Lie.affineMap P.group (aeval c) p)) =
    e (AffineWeil.basePointsEquiv A O Y (AffineWeil.sectionsCoeffEquiv A P.group x))
  rw [hsection, C.affineCoordinates_section, hcoord]
  change e (AffineWeil.tensorUnitPointsEquiv A O Y
    (AffineWeil.pointsEquiv A O Y A
      ((AffineWeil.groupScheme A O Y).affinePointMap (CommAlgCat.ofHom (aeval c)) p))) = _
  rw [AffineWeil.tensorUnitPointsEquiv_apply, AffineWeil.pointsEquiv_naturality,
    affinePointMap_apply]
  dsimp only [e]
  rw [Corepresented.affinePointsEquiv_naturality]
  change (BilinearCoordinate.functor (CommRingCat.of O) C.coeff).map
      (CommAlgCat.ofHom (Algebra.TensorProduct.rid A O O).toAlgHom)
      (AffineWeilBilinear.affineCoordinates A O C.coeff _
        ((AffineWeilBilinear.functor A O C.coeff).map (CommAlgCat.ofHom (aeval c))
          (AffineWeil.pointsEquiv A O Y A[X] p))) = _
  rw [AffineWeilBilinear.affineCoordinates_naturality]
  dsimp only [p, linearCurve]
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  apply Coordinates.ext
  · funext i
    change Algebra.TensorProduct.rid A O O
      (Algebra.TensorProduct.lTensor (S := O) O (aeval c) (α i ⊗ₜ[A] X)) = c • α i
    change Algebra.TensorProduct.rid A O O (α i ⊗ₜ[A] aeval c X) = c • α i
    rw [aeval_X, Algebra.TensorProduct.rid_tmul]
  · change Algebra.TensorProduct.rid A O O
      (Algebra.TensorProduct.lTensor (S := O) O (aeval c) (β ⊗ₜ[A] X)) = c • β
    change Algebra.TensorProduct.rid A O O (β ⊗ₜ[A] aeval c X) = c • β
    rw [aeval_X, Algebra.TensorProduct.rid_tmul]

variable (A F) in
/-- The linear curve passes through the identity and hence has an integral tangent there. -/
theorem linearCurve_has_tangent (α : I → O) (β : O) :
    ∃ Y : (C.canonicalWeilModel A F O K L).LieModule, Y.toMul.val =
      Lie.affineMap (C.canonicalWeilModel A F O K L).group
        (aeval (TrivSqZeroExt.inr 1 : DualNumber A)) (C.linearCurve A F α β) := by
  let P := C.canonicalWeilModel A F O K L
  let w := C.linearCurve A F α β
  refine ⟨Additive.ofMul ⟨_, ?_⟩, rfl⟩
  have he : (TrivSqZeroExt.fstHom (CommRingCat.of A) A A).comp
      (aeval (TrivSqZeroExt.inr 1 : DualNumber A)) = aeval (0 : A) := by
    apply Polynomial.algHom_ext
    simp
  change Lie.reduction P.group (Lie.affineMap P.group
    (aeval (TrivSqZeroExt.inr 1 : DualNumber A)) w) = 1
  rw [Lie.reduction, ← Lie.affineMap_comp, he, C.linearCurve_eval A F α β 0]
  have hzero : (⟨fun i => (0 : A) • α i, (0 : A) • β⟩ : Coordinates C.coeff) = 1 := by
    apply Coordinates.ext
    · funext i
      simp
    · simp
  rw [hzero, map_one, map_one]

end Langlands.GroupScheme.SU3Root.IntegralChart
