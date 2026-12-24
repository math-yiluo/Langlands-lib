import Langlands.Endoscopy.Weighted.KostantBinary
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Ngo.CameralWallTranslation
import Langlands.Ngo.ToralGrading
import Langlands.GroupScheme.Lie.BracketBaseChange

/-! # Opposite root vectors and toral displacements of a binary homomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence GroupScheme.Lie GroupScheme.LocalSplitCell
open Geometry.Building.SplitIntegralPinning GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

local instance {k : Type u} [Field k] : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

namespace KostantRootMaps
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (r : KostantRootMaps p (fun _ => 1))
    (a : p.base.support)

omit [IsAffineHom G.X.hom] in
theorem fieldRootPoint_coeff (w : Ga k ⟶ G) (t : k) :
    AffineWeil.sectionsCoeffEquiv k G (fieldRootPoint w t) = Cameral.Wall.point w t := by
  change (AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom ≫ fieldRootPoint w t = _
  rw [fieldRootPoint, comp_rootPoint]
  have h : (AlgebraicGeometry.PointTopology.ringTestSelfIso k).hom.left =
      𝟙 (Spec (CommRingCat.of k)) := rfl
  rw [h, Scheme.Hom.id_appTop]
  rfl

omit [IsAffineHom G.X.hom] in
theorem fieldRootPoint_inv (w : Ga k ⟶ G) (t : k) :
    (fieldRootPoint w t)⁻¹ = fieldRootPoint w (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← fieldRootPoint_add, add_neg_cancel, fieldRootPoint_zero]

/-- The displacement of a toral vector under the inverse of a root point. -/
theorem root_displacement {w : Ga k ⟶ G} {α : characterLattice p.torus}
    (hw : VectorGroup.IsTorusEquivariant p.inclusion w α) {ξ : lieKernel p.torus.toGrp k}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k} (hx : IsToralTangent ξ x) (t : k) :
    adjoint G k (AffineWeil.sectionsCoeffEquiv k G (fieldRootPoint w t)⁻¹) (toralVector p ξ) =
      toralVector p ξ + (t * x (toralLinear k α)) • targetMapLinear w k (gaEpsilon k) := by
  have he (X : Additive (lieKernel G k)) : Kostant.extend k X = X := by
    apply Additive.toMul.injective
    exact lieKernelMap_id G X.toMul
  rw [fieldRootPoint_inv, fieldRootPoint_coeff, Cameral.Wall.adjoint_point p hw hx, he,
    mul_neg, neg_neg, mul_comm]

/-- Tangent of the lower unipotent in the normalized binary homomorphism. -/
def oppositeVector : Additive (lieKernel G k) :=
  targetMapLinear (r.neg a) k (gaEpsilon k)

theorem oppositeVector_mem :
    r.oppositeVector a ∈ weightSpace p.inclusion (-p.rootDatum.root a) :=
  LinkedRoots.tangent_mem (r.neg_weight a)

theorem binary_double :
    ⁅⁅p.pinning.rootVector a, r.oppositeVector a⁆,
      p.pinning.rootVector a⁆ = p.pinning.rootVector a + p.pinning.rootVector a := by
  rw [oppositeVector, RationalPinned.negative_bracket, Int.cast_one, one_smul,
    PinnedOrbit.coroot_bracket a (p.pinning.rootVector_mem a), two_smul]

variable [Infinite k] {ξ : lieKernel p.torus.toGrp k}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}

theorem binary_upper_action (hx : IsToralTangent ξ x) (t : k) :
    adjoint G k (AffineWeil.sectionsCoeffEquiv k G (r.binary a (sl2Upper t))⁻¹) (toralVector p ξ) =
      toralVector p ξ + (t * x (toralLinear k (p.rootDatum.root a))) • p.pinning.rootVector a := by
  have ht := r.tangent a
  rw [Int.cast_one, one_smul] at ht
  rw [binary_upper, root_displacement (r.pos_weight a) hx, ht]

theorem binary_lower_action (hx : IsToralTangent ξ x) (t : k) :
    adjoint G k (AffineWeil.sectionsCoeffEquiv k G (r.binary a (sl2Lower t))⁻¹) (toralVector p ξ) =
      toralVector p ξ + (t * -x (toralLinear k (p.rootDatum.root a))) •
        r.oppositeVector a := by
  rw [oppositeVector, binary_lower, root_displacement (r.neg_weight a) hx, ← toralLinearMap_apply,
    map_neg, map_neg, toralLinearMap_apply]

end KostantRootMaps
end Langlands.Endoscopy.Weighted
