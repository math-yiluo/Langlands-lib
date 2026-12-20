import Langlands.GroupScheme.Lie.RelativeKernelPresheaf
import Langlands.GroupScheme.TorsorTwistPullback

/-! # Lie coordinates for an action and their pullback -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open Langlands.GroupScheme.Lie FppfTorsor.TwistBaseChange

variable {S T : Scheme.{u}}

/-- Identify a specified action with conjugation on the relative Lie kernel. -/
structure LieChart (G : GroupScheme S) (V : Over S) [ModObj G.X V] where
  points : ∀ W : Over S, (W ⟶ V) ≃ relativeKernel G W
  naturality : ∀ {U W : Over S} (f : U ⟶ W) (x : W ⟶ V),
    (points U (f ≫ x)).val = infinitesimalMap f ≫ (points W x).val
  adjoint : ∀ {W : Over S} (g : W ⟶ G.X) (x : W ⟶ V),
    (points W (g • x)).val =
      (infinitesimalProj W ≫ g) * (points W x).val * (infinitesimalProj W ≫ g)⁻¹

namespace LieChart

variable {J G : GroupScheme S} {V : Over S} [ModObj G.X V]
  (C : LieChart G V) (b : T ⟶ S)

/-- Evaluate a point of the pulled-back group on the thickened test over `S`. -/
def project (G : GroupScheme S) (W : Over T) :
    (infinitesimal W ⟶ ((baseChange b).obj G).X) →*
      (infinitesimal ((Over.map b).obj W) ⟶ G.X) where
  toFun x := (infinitesimalOverIso b W).inv ≫ baseChangePointsEquiv b G (infinitesimal W) x
  map_one' := by rw [map_one, MonObj.comp_one]
  map_mul' x y := by rw [map_mul, MonObj.comp_mul]

theorem project_injective (G : GroupScheme S) (W : Over T) :
    Function.Injective (project b G W) := by
  intro x y h
  apply (baseChangePointsEquiv b G (infinitesimal W)).injective
  exact (cancel_epi (infinitesimalOverIso b W).inv).mp h

theorem project_kernel (G : GroupScheme S) (W : Over T)
    (x : relativeKernel ((baseChange b).obj G) W) :
    project b G W x.val = (relativeKernelBaseChangeEquiv G b W x).val := by
  apply Over.OverMorphism.ext
  rw [relativeKernelBaseChangeEquiv_left]
  exact Category.id_comp _

theorem project_map (θ : J ⟶ G) (W : Over T)
    (j : infinitesimal W ⟶ ((baseChange b).obj J).X) :
    project b G W (j ≫ ((baseChange b).map θ).hom.hom) = project b J W j ≫ θ.hom.hom := by
  change (infinitesimalOverIso b W).inv ≫ baseChangePointsEquiv b G (infinitesimal W)
    (j ≫ ((baseChange b).map θ).hom.hom) = (_ ≫ _) ≫ θ.hom.hom
  rw [baseChangePointsEquiv_comp, Category.assoc]

theorem project_proj {W : Over T} (g : W ⟶ ((baseChange b).obj G).X) :
    project b G W (infinitesimalProj W ≫ g) =
      infinitesimalProj ((Over.map b).obj W) ≫ point b G.X W g := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ ((infinitesimalProj W).left ≫ g.left) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  rfl

theorem project_comp {U W : Over T} (f : U ⟶ W)
    (x : infinitesimal W ⟶ ((baseChange b).obj G).X) :
    project b G U (infinitesimalMap f ≫ x) =
      infinitesimalMap ((Over.map b).map f) ≫ project b G W x := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ ((infinitesimalMap f).left ≫ x.left) ≫ _ =
    (infinitesimalMap f).left ≫ 𝟙 _ ≫ x.left ≫ _
  rw [Category.id_comp, Category.id_comp, Category.assoc]

local instance pulled {G : GroupScheme S} {V : Over S} [ModObj G.X V] {b : T ⟶ S} :
    ModObj ((baseChange b).obj G).X ((Over.pullback b).obj V) :=
  action b G V

private def pulledPoints (W : Over T) :
    (W ⟶ (Over.pullback b).obj V) ≃ relativeKernel ((baseChange b).obj G) W :=
  (point b V W).trans ((C.points _).trans (relativeKernelBaseChangeEquiv G b W).symm)

private lemma project_pulledPoints {W : Over T} (x : W ⟶ (Over.pullback b).obj V) :
    project b G W (C.pulledPoints b W x).val = (C.points _ (point b V W x)).val := by
  rw [project_kernel]
  exact congrArg Subtype.val ((relativeKernelBaseChangeEquiv G b W).apply_symm_apply _)

/-- Use the pulled-back action on the actual pullback of the given space. -/
def pullback : LieChart ((baseChange b).obj G) ((Over.pullback b).obj V) where
  points := C.pulledPoints b
  naturality f x := by
    apply project_injective b G _
    rw [project_pulledPoints, project_comp, project_pulledPoints,
      point, Adjunction.homEquiv_naturality_left_symm, C.naturality]
  adjoint g x := by
    apply project_injective b G _
    rw [project_pulledPoints, point_smul, C.adjoint, map_mul, map_mul, map_inv,
      project_proj, project_pulledPoints]

theorem project_points {W : Over T} (x : W ⟶ (Over.pullback b).obj V) :
    project b G W ((C.pullback b).points W x).val = (C.points _ (point b V W x)).val :=
  C.project_pulledPoints b x

/-- Restriction of a global infinitesimal element to a changed base and test. -/
def restrict (j : relativeKernel J (𝟙_ _)) (W : Over T) :
    relativeKernel ((baseChange b).obj J) W :=
  (relativeKernelBaseChangeEquiv J b W).symm (relativeKernelMap J (toUnit _) j)

theorem project_restrict (j : relativeKernel J (𝟙_ _)) (W : Over T) :
    project b J W (restrict b j W).val =
      infinitesimalMap (toUnit ((Over.map b).obj W)) ≫ j.val := by
  rw [project_kernel, restrict, Equiv.apply_symm_apply]
  rfl

theorem restrict_comp (j : relativeKernel J (𝟙_ _)) {U W : Over T} (f : U ⟶ W) :
    relativeKernelMap _ f (restrict b j W) = restrict b j U := by
  apply Subtype.ext
  apply project_injective b J U
  change project b J U (infinitesimalMap f ≫ _) = _
  rw [project_comp, project_restrict, project_restrict, ← infinitesimalMap_comp_assoc,
    comp_toUnit]

end LieChart

end Langlands.GroupScheme.Loop
