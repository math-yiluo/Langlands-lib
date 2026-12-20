import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.Torus.InducedQuotientPointSurjectivityProof
import Langlands.GroupScheme.SolvablePoints
import Langlands.GroupScheme.Rational.CenterQuotientModel
import Langlands.GroupScheme.GaloisPointRational
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Descent of twisted conjugation along an induced central extension

For the central extension `1 → C → J → H → 1` of an `Auxiliary` datum over a nonarchimedean
local field, the map `J(F) → H(F)` is surjective, open, with kernel `C(F)`, and twisted
conjugation upstairs descends to a right action of `H(F)` through arbitrary lifts. This proves
`AuxiliaryActionStatement`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

section Center

/-- The pullback equivalence on points sends a pulled-back section to the section composed
with the base morphism. -/
theorem baseChangePointsEquiv_basePointExtension {S S' : Scheme.{u}} (b : S' ⟶ S)
    (G : GroupScheme S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    baseChangePointsEquiv b G (Over.mk (𝟙 S')) (basePointExtension b G x) =
      (Over.homMk b (by simp) : (Over.map b).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S)) ≫ x :=
  (baseChangePointsEquiv b G (Over.mk (𝟙 S'))).apply_symm_apply _

/-- Applying a base-changed homomorphism to a pulled-back section gives the pullback of the
image section. -/
theorem basePointExtension_comp {S S' : Scheme.{u}} (b : S' ⟶ S) {G G' : GroupScheme S}
    (f : G ⟶ G') (x : Over.mk (𝟙 S) ⟶ G.X) :
    basePointExtension b G x ≫ ((GroupScheme.baseChange b).map f).hom.hom =
      basePointExtension b G' (x ≫ f.hom.hom) := by
  apply (baseChangePointsEquiv b G' (Over.mk (𝟙 S'))).injective
  rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_basePointExtension,
    baseChangePointsEquiv_basePointExtension, Category.assoc]

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}

/-- A geometrically inner automorphism fixes every rational point of the centre. -/
theorem GeometricallyInner.map_eq_of_mem_center {φ : J ≅ J} (hφ : GeometricallyInner φ)
    {z : rationalPoints J} (hz : z ∈ (center J).carrier (Over.mk (𝟙 _))) :
    rationalPoints.map φ.hom z = z := by
  obtain ⟨t, ht⟩ := hφ
  have hb := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Flat (toAlgebraicClosure F) := hb.2.1
  have : Surjective (toAlgebraicClosure F) := hb.1
  have : Epi (toAlgebraicClosure F) := Flat.epi_of_flat_of_surjective _
  apply basePointExtension_injective (toAlgebraicClosure F) J
  rw [rationalPoints.map_apply, ← basePointExtension_comp]
  change _ ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso φ).hom.hom.hom = _
  rw [ht, comp_innerIso_hom]
  set w := basePointExtension (toAlgebraicClosure F) J z
  set e := baseChangePointsEquiv (toAlgebraicClosure F) J (Over.mk (𝟙 _))
  have hw : ∀ y, Commute w y := by
    intro y
    have h1 : e w ∈ (center J).carrier ((Over.map (toAlgebraicClosure F)).obj (Over.mk (𝟙 _))) := by
      rw [baseChangePointsEquiv_basePointExtension]
      exact (center J).comp_mem _ hz
    have h2 := (commute_of_mem_center h1 (e y)).map e.symm
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h2
  rw [← (hw _).eq, mul_inv_cancel_right]

end Center

/-- Surjectivity on rational points follows from surjectivity on points with coefficients in
the ground field. -/
theorem rationalPoints_map_surjective_of_affinePoints {k : Type u} [Field k]
    {G G' : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ G') (hf : Function.Surjective (G.affinePointsTarget f (CommAlgCat.of k k))) :
    Function.Surjective (rationalPoints.map f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (GaloisPointComparison.rationalCoeffEquiv k G' y)
  refine ⟨(GaloisPointComparison.rationalCoeffEquiv k G).symm x, ?_⟩
  apply (GaloisPointComparison.rationalCoeffEquiv k G').injective
  rw [GaloisPointComparison.rationalCoeffEquiv_map, MulEquiv.apply_symm_apply, hx]

namespace Auxiliary

variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- The projection is surjective on rational points. -/
theorem project_surjective : Function.Surjective E.project :=
  rationalPoints_map_surjective_of_affinePoints E.π
    (inducedTorusQuotientPointSurjectivity F F E.C J H E.i E.π E.induced E.closed E.central
      E.upstairs.isConnectedReductive E.downstairs.isConnectedReductive E.quotient)

/-- The kernel of the projection on rational points is the image of the centre. -/
theorem project_ker : E.project.ker = E.includeCenter.range :=
  rationalPoints_ker_eq_range_of_fppfQuotient E.i E.π E.quotient

/-- The upstairs automorphism fixes the rational points of the central torus. -/
theorem map_includeCenter (c : rationalPoints E.C.toGrp) :
    rationalPoints.map φ.hom (E.includeCenter c) = E.includeCenter c :=
  E.innerUp.map_eq_of_mem_center (E.central _ c)

/-- Twisted conjugation by a rational point of the central torus is trivial. -/
theorem conj_includeCenter (c : rationalPoints E.C.toGrp) (p : rationalPoints J) :
    (rationalTwist φ).conj (E.includeCenter c) p = p := by
  change (E.includeCenter c)⁻¹ * p * rationalPoints.map φ.hom (E.includeCenter c) = p
  rw [E.map_includeCenter, mul_assoc,
    Subgroup.mem_center_iff.mp (E.central.map_mem_center c) p, inv_mul_cancel_left]

/-- Twisted conjugation depends only on the projection of the conjugating point. -/
theorem conj_eq_of_project_eq {x y : rationalPoints J} (h : E.project x = E.project y)
    (p : rationalPoints J) :
    (rationalTwist φ).conj x p = (rationalTwist φ).conj y p := by
  have hm : x⁻¹ * y ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rw [E.project_ker] at hm
  obtain ⟨c, hc⟩ := hm
  have hy : y = x * E.includeCenter c := by rw [hc, mul_inv_cancel_left]
  rw [hy, TwistedSpace.conj_mul, E.conj_includeCenter]

/-- The projection intertwines the two twisted conjugations. -/
theorem project_conj (x p : rationalPoints J) :
    E.project ((rationalTwist φ).conj x p) =
      (rationalTwist θ).conj (E.project x) (E.project p) := by
  change E.project (x⁻¹ * p * rationalPoints.map φ.hom x) =
    (E.project x)⁻¹ * E.project p * rationalPoints.map θ.hom (E.project x)
  rw [map_mul, map_mul, map_inv]
  congr 1
  change (x ≫ φ.hom.hom.hom) ≫ E.π.hom.hom = (x ≫ E.π.hom.hom) ≫ θ.hom.hom.hom
  have h := congrArg (fun f : J ⟶ H => x ≫ f.hom.hom) E.intertwines
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

/-- A chosen rational lift of a rational point downstairs. -/
def lift (x : rationalPoints H) : rationalPoints J :=
  Function.surjInv E.project_surjective x

/-- The chosen lift projects to the given point. -/
theorem project_lift (x : rationalPoints H) : E.project (E.lift x) = x :=
  Function.surjInv_eq E.project_surjective x

/-- Conjugation through a chosen lift. -/
def act (x : rationalPoints H) (p : rationalPoints J) : rationalPoints J :=
  (rationalTwist φ).conj (E.lift x) p

/-- Acting through the projection of `x` is twisted conjugation by `x` itself. -/
theorem act_project (x p : rationalPoints J) :
    E.act (E.project x) p = (rationalTwist φ).conj x p :=
  E.conj_eq_of_project_eq (E.project_lift _) p

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType J.X.hom] in
/-- The projection is continuous on rational points. -/
theorem continuous_project : Continuous E.project :=
  continuous_rationalPointMap F E.π.hom.hom

/-- The open mapping theorem for the projection. -/
theorem isOpenMap_project : IsOpenMap E.project :=
  MonoidHom.isOpenMap_of_sigmaCompact E.project E.project_surjective E.continuous_project

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
/-- Twisted conjugation upstairs is continuous in the conjugating point. -/
theorem continuous_conj (p : rationalPoints J) :
    Continuous fun x => (rationalTwist φ).conj x p := by
  change Continuous fun x : rationalPoints J => x⁻¹ * p * rationalPoints.map φ.hom x
  exact (continuous_inv.mul continuous_const).mul (continuous_rationalPointMap F φ.hom.hom.hom)

/-- The action is continuous in the acting point, since the projection is a quotient map. -/
theorem continuous_act (p : rationalPoints J) : Continuous fun x => E.act x p := by
  have hq : Topology.IsQuotientMap E.project :=
    E.isOpenMap_project.isQuotientMap E.continuous_project E.project_surjective
  rw [hq.continuous_iff]
  have : ((fun x => E.act x p) ∘ E.project) = fun x => (rationalTwist φ).conj x p :=
    funext fun x => E.act_project x p
  rw [this]
  exact continuous_conj p

/-- The action of the downstairs rational points through arbitrary lifts. -/
def action : E.Action where
  surjective := E.project_surjective
  kernel := E.project_ker
  openMap := E.isOpenMap_project
  act := E.act
  lifted := E.act_project
  continuous := E.continuous_act
  projects x p := by
    obtain ⟨y, rfl⟩ := E.project_surjective x
    rw [E.act_project, E.project_conj]
  mul x y p := by
    obtain ⟨a, rfl⟩ := E.project_surjective x
    obtain ⟨b, rfl⟩ := E.project_surjective y
    rw [← map_mul, E.act_project, E.act_project, E.act_project, TwistedSpace.conj_mul]

end Topology

end Auxiliary

/-- Lifting points and descending conjugation along the induced central extension. -/
theorem auxiliaryAction : AuxiliaryActionStatement.{u} := by
  intro F _ _ _ _ _ H J _ _ _ _ θ φ E
  exact ⟨E.action⟩

end Langlands.Endoscopy.SimultaneousTransfer
