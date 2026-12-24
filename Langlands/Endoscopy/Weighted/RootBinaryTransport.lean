import Langlands.Endoscopy.Weighted.IntegralReflectionTransport
import Langlands.Endoscopy.Weighted.KostantBinaryAction
import Langlands.GroupScheme.MatrixRepresentation.AdditiveConjugation
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # The binary homomorphism at an arbitrary root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.LocalSplitCell GroupScheme.SplitExistence Geometry.Building.SplitIntegralPinning
open GroupScheme.Lie GroupScheme.LinkedRootParametrization GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

attribute [local instance] RationalPinned.gaAffine

namespace KostantRootMaps.RootLift
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {U : Subgroup (rationalPoints G)}
    {i : p.rootIndex} (N : RootLift p U i) (r : KostantRootMaps p (fun _ => 1))

def upperMap : Ga k ⟶ G := VectorGroup.conjugateMap (r.pos N.source) N.n
def lowerMap : Ga k ⟶ G := VectorGroup.conjugateMap (r.neg N.source) N.n

theorem upper_weight : VectorGroup.IsTorusEquivariant p.inclusion (N.upperMap r) (p.rootDatum.root i) := by
  rw [← N.root]
  exact (r.pos_weight N.source).conjugateMap N.normalizes

theorem lower_weight : VectorGroup.IsTorusEquivariant p.inclusion (N.lowerMap r) (-p.rootDatum.root i) := by
  rw [← N.root, ← map_neg]
  exact (r.neg_weight N.source).conjugateMap N.normalizes

def upperVector : Additive (lieKernel G k) := targetMapLinear (N.upperMap r) k (gaEpsilon k)
def lowerVector : Additive (lieKernel G k) := targetMapLinear (N.lowerMap r) k (gaEpsilon k)

theorem upper_mem : N.upperVector r ∈ weightSpace p.inclusion (p.rootDatum.root i) :=
  LinkedRoots.tangent_mem (N.upper_weight r)

theorem lower_mem : N.lowerVector r ∈ weightSpace p.inclusion (-p.rootDatum.root i) :=
  LinkedRoots.tangent_mem (N.lower_weight r)

theorem upperVector_eq : N.upperVector r = adjoint G k (AffineWeil.sectionsCoeffEquiv k G N.n)
    (p.pinning.rootVector N.source) := by
  have ht := r.tangent N.source
  rw [Int.cast_one, one_smul] at ht
  rw [upperVector, upperMap, VectorGroup.conjugateMap, targetMapLinear_comp, LinearMap.comp_apply,
    ht, targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]

theorem lowerVector_eq : N.lowerVector r = adjoint G k (AffineWeil.sectionsCoeffEquiv k G N.n)
    (r.oppositeVector N.source) := by
  rw [lowerVector, lowerMap, VectorGroup.conjugateMap, targetMapLinear_comp, LinearMap.comp_apply,
    targetMapLinear_innerIso, Geometry.Building.constantPoint_eq_sectionsCoeffEquiv]
  rfl

theorem upper_ne_zero : N.upperVector r ≠ 0 := by
  intro h
  rw [upperVector_eq] at h
  apply p.pinning.rootVector_ne_zero N.source
  have he := congrArg (adjoint G k (AffineWeil.sectionsCoeffEquiv k G N.n)⁻¹) h
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at he

theorem double : ⁅⁅N.upperVector r, N.lowerVector r⁆, N.upperVector r⁆ =
    N.upperVector r + N.upperVector r := by
  let := p.isConnectedReductive.smooth
  rw [upperVector_eq, lowerVector_eq, ← Lie.adjoint_lie, ← Lie.adjoint_lie,
    r.binary_double, map_add]

variable [Infinite k]

/-- The binary homomorphism with both coordinates transported by the same lift. -/
def binary : Matrix.SpecialLinearGroup (Fin 2) k →* rationalPoints G :=
  (MulAut.conj N.n).toMonoidHom.comp (r.binary N.source)

theorem binary_apply (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    N.binary r g = N.n * r.binary N.source g * N.n⁻¹ := rfl

omit [Infinite k] [IsAffineHom G.X.hom] in
theorem fieldRootPoint_conjugateMap (w : Ga k ⟶ G) (n : rationalPoints G) (t : k) :
    fieldRootPoint (VectorGroup.conjugateMap w n) t = n * fieldRootPoint w t * n⁻¹ := by
  rw [fieldRootPoint, rootPoint, VectorGroup.comp_conjugateMap, GroupScheme.constantPoint_self]
  rfl

theorem binary_upper (t : k) : N.binary r (sl2Upper t) = fieldRootPoint (N.upperMap r) t := by
  rw [binary_apply, KostantRootMaps.binary_upper, upperMap, fieldRootPoint_conjugateMap]

theorem binary_lower (t : k) : N.binary r (sl2Lower t) = fieldRootPoint (N.lowerMap r) t := by
  rw [binary_apply, KostantRootMaps.binary_lower, lowerMap, fieldRootPoint_conjugateMap]

theorem binary_diag (t : kˣ) : N.binary r (sl2Diag t) =
    cocharacterPoint p.inclusion (p.rootDatum.coroot i) t := by
  let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let a := (Gm.pointsEquiv _ Z).symm (Units.map (secMap k).toMonoidHom t)
  have h := N.normalizes.conj_comp Z (a ≫ (CommGroupScheme.groupHom
    (p.rootDatum.coroot N.source)).hom.hom)
  rw [GroupScheme.constantPoint_self, ← comp_groupHom_comp, N.coroot, Category.assoc,
    Category.assoc] at h
  rw [binary_apply, KostantRootMaps.binary_diag]
  exact h

variable {ξ : lieKernel p.torus.toGrp k} {z : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}

theorem upper_action (hz : IsToralTangent ξ z) (t : k) :
    adjoint G k (AffineWeil.sectionsCoeffEquiv k G (N.binary r (sl2Upper t))⁻¹) (toralVector p ξ) =
      toralVector p ξ + (t * z (toralLinear k (p.rootDatum.root i))) • N.upperVector r := by
  rw [binary_upper]
  exact root_displacement (N.upper_weight r) hz t

theorem lower_action (hz : IsToralTangent ξ z) (t : k) :
    adjoint G k (AffineWeil.sectionsCoeffEquiv k G (N.binary r (sl2Lower t))⁻¹) (toralVector p ξ) =
      toralVector p ξ + (t * -z (toralLinear k (p.rootDatum.root i))) • N.lowerVector r := by
  rw [binary_lower, root_displacement (N.lower_weight r) hz, ← toralLinearMap_apply,
    map_neg, map_neg, toralLinearMap_apply]
  rfl

end KostantRootMaps.RootLift
end Langlands.Endoscopy.Weighted
