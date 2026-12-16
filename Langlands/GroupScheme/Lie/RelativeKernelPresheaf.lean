import Langlands.GroupScheme.Lie.RelativeVectorOfPoints
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange
import Mathlib.CategoryTheory.HomCongr

/-! # The relative Lie kernel as a presheaf and its base change -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

variable {S U : Scheme.{u}}

@[simp] lemma infinitesimalMap_id (T : Over S) :
    infinitesimalMap (𝟙 T) = 𝟙 (infinitesimal T) := by
  apply Over.OverMorphism.ext
  exact prod.map_id_id

@[reassoc] lemma infinitesimalMap_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    infinitesimalMap (f ≫ g) = infinitesimalMap f ≫ infinitesimalMap g := by
  apply Over.OverMorphism.ext
  change prod.map (f.left ≫ g.left) (𝟙 dualSpec) =
    prod.map f.left (𝟙 dualSpec) ≫ prod.map g.left (𝟙 dualSpec)
  rw [prod.map_map, Category.id_comp]

@[reassoc] lemma infinitesimalZero_map {X Y : Over S} (f : X ⟶ Y) :
    infinitesimalZero X ≫ infinitesimalMap f = f ≫ infinitesimalZero Y := by
  apply Over.OverMorphism.ext
  let z := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (ULift.{u} ℤ)
    (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom)
  change prod.lift (𝟙 X.left) (specULiftZIsTerminal.from X.left ≫ z) ≫
    prod.map f.left (𝟙 dualSpec) =
    f.left ≫ prod.lift (𝟙 Y.left) (specULiftZIsTerminal.from Y.left ≫ z)
  apply prod.hom_ext
  · simp
  · simp only [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    rw [← Category.assoc, specULiftZIsTerminal.hom_ext (f.left ≫ _) _]

variable (G : GroupScheme S)

/-- Restriction on the actual kernel points. -/
def relativeKernelMap {X Y : Over S} (f : X ⟶ Y) (x : relativeKernel G Y) :
    relativeKernel G X :=
  ⟨infinitesimalMap f ≫ x.val, by
    rw [infinitesimalZero_map_assoc, x.property, MonObj.comp_one]⟩

/-- Identity-kernel points with restriction by the product of a test morphism
and the identity of the integral dual numbers. -/
def relativeKernelPresheaf : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj X := ULift.{u + 1} (relativeKernel G X.unop)
  map f := ↾fun x => ULift.up (relativeKernelMap G f.unop x.down)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg ULift.up
    apply Subtype.ext
    change infinitesimalMap (𝟙 X.unop) ≫ x.down.val = x.down.val
    rw [infinitesimalMap_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg ULift.up
    apply Subtype.ext
    exact infinitesimalMap_comp_assoc g.unop f.unop x.down.val

/-- Regard the natural bijections of a relative Lie scheme as a representation. -/
def RelativeVector.yonedaIso {G : GroupScheme S} (V : RelativeVector G) :
    (schemeYoneda S).obj V.X ≅ relativeKernelPresheaf G :=
  NatIso.ofComponents (fun T =>
    (Equiv.ulift.trans ((V.points T.unop).trans Equiv.ulift.symm)).toIso) (by
      intro T T' f
      ext x
      exact congrArg ULift.up (Subtype.ext (V.naturality f.unop x.down)))

/-- An affine representation of the kernel presheaf gives a model with action. -/
def RelativeVector.ofYonedaIso {G : GroupScheme S} {X : Over S} (ha : IsAffineHom X.hom)
    (e : (schemeYoneda S).obj X ≅ relativeKernelPresheaf G) : RelativeVector G :=
  .ofPoints ha (fun T => Equiv.ulift.symm.trans
    ((e.app (op T)).toEquiv.trans Equiv.ulift)) (by
      intro T T' f x
      exact congrArg (fun k : ULift.{u + 1} (T' ⟶ X) ⟶ ULift.{u + 1} (relativeKernel G T) =>
        (k (ULift.up x)).down.val) (e.hom.naturality f.op))

variable (b : U ⟶ S)

/-- Reassociating the structure map leaves the absolute thickening unchanged. -/
def infinitesimalOverIso (T : Over U) :
    (Over.map b).obj (infinitesimal T) ≅ infinitesimal ((Over.map b).obj T) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ prod.fst ≫ T.hom ≫ b = (prod.fst ≫ T.hom) ≫ b
    rw [Category.id_comp, Category.assoc])

/-- Project a kernel point to the original group, viewing the test over the
old base by composition. -/
def relativeKernelBaseChangeEquiv (T : Over U) :
    relativeKernel ((GroupScheme.baseChange b).obj G) T ≃
      relativeKernel G ((Over.map b).obj T) := by
  refine Equiv.subtypeEquiv ((baseChangePointsEquiv b G (infinitesimal T)).toEquiv.trans
    (Iso.homCongr (infinitesimalOverIso b T) (Iso.refl G.X))) ?_
  intro x
  change infinitesimalZero T ≫ x = 1 ↔ infinitesimalZero ((Over.map b).obj T) ≫
    (infinitesimalOverIso b T).inv ≫ baseChangePointsEquiv b G (infinitesimal T) x ≫ 𝟙 G.X = 1
  have hz : infinitesimalZero ((Over.map b).obj T) ≫ (infinitesimalOverIso b T).inv =
      (Over.map b).map (infinitesimalZero T) := by
    apply Over.OverMorphism.ext
    exact Category.comp_id (infinitesimalZero T).left
  rw [Category.comp_id, ← Category.assoc, hz, ← baseChangePointsEquiv_naturality,
    ← map_one (baseChangePointsEquiv b G T)]
  exact (baseChangePointsEquiv b G T).injective.eq_iff.symm

lemma relativeKernelBaseChangeEquiv_left (T : Over U)
    (x : relativeKernel ((GroupScheme.baseChange b).obj G) T) :
    (relativeKernelBaseChangeEquiv G b T x).val.left = x.val.left ≫ pullback.fst G.X.hom b := by
  change 𝟙 _ ≫ (x.val.left ≫ pullback.fst G.X.hom b) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Restriction of the kernel presheaf to the new base is the kernel presheaf
of the pulled-back group. -/
def relativeKernelBaseChangeIso :
    relativeKernelPresheaf ((GroupScheme.baseChange b).obj G) ≅
      (Over.map b).op ⋙ relativeKernelPresheaf G :=
  NatIso.ofComponents (fun T => (Equiv.ulift.trans
    ((relativeKernelBaseChangeEquiv G b T.unop).trans Equiv.ulift.symm)).toIso) (by
    intro T T' f
    ext x
    apply congrArg ULift.up
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change (relativeKernelBaseChangeEquiv G b T'.unop
      (relativeKernelMap _ f.unop x.down)).val.left =
      (infinitesimalMap ((Over.map b).map f.unop)).left ≫
        (relativeKernelBaseChangeEquiv G b T.unop x.down).val.left
    rw [relativeKernelBaseChangeEquiv_left, relativeKernelBaseChangeEquiv_left]
    exact Category.assoc (infinitesimalMap f.unop).left x.down.val.left _)

end Langlands.GroupScheme.Lie
