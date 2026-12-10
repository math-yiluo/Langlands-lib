import Langlands.Shimura.Coefficients.EtaleInverseImageFrameEvaluation
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-! # Detecting maps by evaluation on étale charts -/

noncomputable section

universe u v

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {G : Type u} [Group G]

/-- In a chart equipped with a lift to the finite geometric torsor, evaluation
in the lifted frame identifies the associated sections with constant sections. -/
theorem etaleAssociatedSectionEvaluation_isIso {X : Scheme.{u}} (Y : Action X.Etale G)
    (hY : IsFiniteGeometricTorsor X Y) (M : Action (ModuleCat.{u} R) G)
    {Q : X.Etale} (b : Q ⟶ Y.V) :
    IsIso (etaleAssociatedSectionEvaluation Y M Q b) := by
  let F := ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).mapAction G).obj M
  let U := Over.mk b
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (associatedEvaluation_bijective X.smallEtaleTopology Y F U
      (etaleTorsorSectionSplitting X G Y hY R F.V U))

/-- The same evaluation identifies sections after inverse image, by the
comparison for the base-changed finite geometric torsor. -/
theorem inverseImageAssociatedSectionEvaluation_isIso {X Z : Scheme.{u}} (f : Z ⟶ X)
    (Y : Action X.Etale G) (hY : IsFiniteGeometricTorsor X Y)
    (M : Action (ModuleCat.{u} R) G) {Q : Z.Etale}
    (b : Q ⟶ ((etaleTorsorPullbackFunctor f G).obj Y).V) :
    IsIso (inverseImageAssociatedSectionEvaluation f Y M b) := by
  let e := (inverseImageConstantAssociatedIso f R Y hY).app M
  let := etaleAssociatedSectionEvaluation_isIso ((etaleTorsorPullbackFunctor f G).obj Y)
    (IsFiniteGeometricTorsor.pullback f Y hY) M b
  change IsIso (e.hom.hom.app (op Q) ≫
    etaleAssociatedSectionEvaluation ((etaleTorsorPullbackFunctor f G).obj Y) M Q b)
  let : IsIso (e.hom.hom.app (op Q)) :=
    inferInstanceAs (IsIso (((sheafToPresheaf _ _).map e.hom).app (op Q)))
  infer_instance

/-- The section isomorphism furnished by a frame on the pulled-back torsor. -/
def inverseImageAssociatedSectionEvaluationIso {X Z : Scheme.{u}} (f : Z ⟶ X)
    (Y : Action X.Etale G) (hY : IsFiniteGeometricTorsor X Y)
    (M : Action (ModuleCat.{u} R) G) {Q : Z.Etale}
    (b : Q ⟶ ((etaleTorsorPullbackFunctor f G).obj Y).V) :
    ((inverseImage f R).obj ((etaleAssociatedFunctor X Y).obj M)).obj.obj (op Q) ≅
      ((constantSheaf Z.smallEtaleTopology (ModuleCat.{u} R)).obj M.V).obj.obj (op Q) := by
  let := inverseImageAssociatedSectionEvaluation_isIso f Y hY M b
  exact asIso (inverseImageAssociatedSectionEvaluation f Y M b)

/-- A morphism of sheaves is determined by its components on charts mapping
to a family of objects that covers the base. -/
theorem moduleSheaf_hom_ext_of_cover_charts {X : Scheme.{u}} {A B : ModuleSheaf X R}
    {ι : Type v} {Y : ι → X.Etale} (hY : X.smallEtaleTopology.CoversTop Y)
    {f g : A ⟶ B} (h : ∀ {Q : X.Etale} (i : ι), (Q ⟶ Y i) →
      f.hom.app (op Q) = g.hom.app (op Q)) :
    f = g := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun Q => ?_)
  refine Presheaf.IsSheaf.hom_ext B.property (hY.cover Q.unop) _ _ ?_
  rintro ⟨W, a, ⟨i, ⟨b⟩⟩⟩
  change f.hom.app Q ≫ B.obj.map a.op = g.hom.app Q ≫ B.obj.map a.op
  rw [← f.hom.naturality a.op, ← g.hom.naturality a.op, h i b]

end Langlands.Shimura.Coefficients
