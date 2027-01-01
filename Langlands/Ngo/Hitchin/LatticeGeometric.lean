import Langlands.Ngo.Hitchin.LatticeBaseChange
import Langlands.Ngo.Hitchin.LatticeRefinement
import Langlands.Ngo.Hitchin.RigidifiedResidual

/-! # Geometric coordinates for the refined local quotient -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K]
local notation "B₀" => Spec (CommRingCat.of K)
local notation "pt" => Over.mk (𝟙 B₀)

namespace OrbitReduction

section Lift

variable {S : Scheme.{u}} (b : Spec (CommRingCat.of K) ⟶ S)

private def reindex : (Over.map b).obj pt ≅ Over.mk b := Over.isoMk (Iso.refl _) rfl

/-- View a geometric point over the old base as a rational point of the pullback. -/
def liftPoint (X : Over S) : (Over.mk b ⟶ X) ≃ (pt ⟶ (Over.pullback b).obj X) :=
  (Iso.homCongr (reindex b).symm (Iso.refl X)).trans ((Over.mapPullbackAdj b).homEquiv pt X)

/-- The group version of `liftPoint`. -/
def liftGroup (G : GroupScheme S) :
    (Over.mk b ⟶ G.X) ≃* (pt ⟶ ((baseChange b).obj G).X) where
  __ := liftPoint b G.X
  map_mul' x y := by
    change (baseChangePointsEquiv b G pt).symm ((reindex b).hom ≫ (x * y) ≫ 𝟙 _) =
      (baseChangePointsEquiv b G pt).symm ((reindex b).hom ≫ x ≫ 𝟙 _) *
      (baseChangePointsEquiv b G pt).symm ((reindex b).hom ≫ y ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id, Category.comp_id, MonObj.comp_mul, map_mul]

theorem liftGroup_comp {G H : GroupScheme S} (f : G ⟶ H) (g : Over.mk b ⟶ G.X) :
    liftGroup b G g ≫ ((baseChange b).map f).hom.hom = liftGroup b H (g ≫ f.hom.hom) := by
  apply (baseChangePointsEquiv b H pt).injective
  erw [baseChangePointsEquiv_comp]
  change (baseChangePointsEquiv b G pt ((baseChangePointsEquiv b G pt).symm
      ((reindex b).hom ≫ g ≫ 𝟙 _))) ≫ f.hom.hom =
    baseChangePointsEquiv b H pt ((baseChangePointsEquiv b H pt).symm
      ((reindex b).hom ≫ (g ≫ f.hom.hom) ≫ 𝟙 _))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Category.comp_id,
    Category.comp_id, Category.assoc]

theorem liftPoint_act {G : GroupScheme S} {X : Over S} (a : SchemeAction G X)
    (g : Over.mk b ⟶ G.X) (x : Over.mk b ⟶ X) :
    liftPoint b X (a.act g x) = (Lie.pullAction b a).act (liftGroup b G g) (liftPoint b X x) := by
  apply ((Over.mapPullbackAdj b).homEquiv pt X).symm.injective
  rw [Lie.pullAction_apply]
  change ((Over.mapPullbackAdj b).homEquiv pt X).symm (((Over.mapPullbackAdj b).homEquiv pt X)
    ((reindex b).hom ≫ a.act g x ≫ 𝟙 _)) =
    a.act (baseChangePointsEquiv b G pt ((baseChangePointsEquiv b G pt).symm
      ((reindex b).hom ≫ g ≫ 𝟙 _))) (((Over.mapPullbackAdj b).homEquiv pt X).symm
        (((Over.mapPullbackAdj b).homEquiv pt X) ((reindex b).hom ≫ x ≫ 𝟙 _)))
  rw [Equiv.symm_apply_apply, MulEquiv.apply_symm_apply, Equiv.symm_apply_apply,
    Category.comp_id, Category.comp_id, Category.comp_id, a.naturality]

end Lift

variable {G Q : GroupScheme (Spec (.of K))} {X Y : Over (Spec (.of K))}
  (D : OrbitReduction G Q X Y)
  {k : Type u} [Field k] {C : Over (Spec (.of k))} {B : Over C.left}
  {J : CommGroupScheme B.left} [Smooth J.X.hom] {t : Spec (CommRingCat.of K) ⟶ Spec (.of k)}
  {p : Parameter C B (Over.mk t)} {x : Over.mk t ⟶ C}
  (W : RigidifiedRepresentation C J p x) (m : Q ⟶ W.group.toGrp)

abbrev product : ResidualProduct B₀ :=
  W.residualProduct Q Y D.residualAction m.hom.hom inferInstance

variable [IsAlgClosed K]

private theorem surj {V Z : Over B₀} (r : V ⟶ Z) (he : Etale r.left) (hs : Surjective r.left) :
    Function.Surjective (fun z : pt ⟶ V => z ≫ r) := by
  intro y
  obtain ⟨z, hz⟩ := exists_point_lift_of_locallyOfFiniteType_surjective (K := K) r.left y.left
  refine ⟨Over.homMk z ?_, Over.OverMorphism.ext hz⟩
  rw [← Over.w r]
  exact (Category.assoc z r.left Z.hom).symm.trans ((hz =≫ Z.hom).trans (Over.w y))

variable {L : Type v} {A : Type w} [Group L] [MulAction L A]
  (e : L ≃* (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X))
  (i : A ≃ (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X))
  (ha : ∀ l a, i (l • a) = D.action.act (e l) (i a))

/-- Geometric quotient maps in any equivariant coordinates on the original factors. -/
def localQuotient : (D.product W m).LocalQuotient pt L A where
  groupMap := {
    toFun := fun l => e l ≫ D.project.hom.hom
    map_one' := by rw [map_one, MonObj.one_comp]
    map_mul' := by intro l n; rw [map_mul, MonObj.mul_comp] }
  spaceMap a := i a ≫ D.reduce
  group_surj := (surj _ D.etale D.surjective).comp e.surjective
  space_surj := (surj _ D.torsor.1 D.torsor.2.1).comp i.surjective
  equivariant l a := by rw [ha, D.equivariant]; rfl
  transitive a c h := by
    obtain ⟨d, ⟨hd, hdc⟩, _⟩ := (D.torsor.2.2 pt (i a)).2 (i c) h
    obtain ⟨l, rfl⟩ := e.surjective d
    exact ⟨l, hd, i.injective ((ha l a).trans hdc)⟩
  free l a h hfix := by
    have hu := (D.torsor.2.2 pt (i a)).2 (i a) rfl
    apply e.injective
    rw [map_one]
    exact hu.unique ⟨h, (ha l a).symm.trans (congrArg i hfix)⟩
      ⟨MonObj.one_comp _, D.action.act_one _⟩

end OrbitReduction

namespace LatticeReduction.GluingRefinement

open OrbitReduction

variable {F : Type u} [Field F] [Finite F]
  {G Q E : CommGroupScheme (Spec (.of F))} {X Y : Over (Spec (.of F))}
  {D : LatticeReduction G Q X Y} {f : G.toGrp ⟶ E.toGrp}
  (R : D.GluingRefinement f) [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType X.hom]
  (hc : HasQuasiCompactGeometricStabilizers F G D.action)
  (b : Spec (CommRingCat.of K) ⟶ Spec (.of F))

/-- The actual refined reduction over the geometric base. -/
abbrev geometricReduction :=
  (R.fine.toOrbitReduction (by rw [R.sameAction]; exact hc)).pull b

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} {B : Over C.left}
  {J : CommGroupScheme B.left} [Smooth J.X.hom] {t : Spec (CommRingCat.of K) ⟶ Spec (.of k)}
  {p : Parameter C B (Over.mk t)} {x : Over.mk t ⟶ C}
  (W : RigidifiedRepresentation C J p x)
  (j : (baseChange b).obj E.toGrp ⟶ W.group.toGrp)

/-- Pull back descended gluing and compare its target to the chosen framed group. -/
abbrev geometricGluing := (baseChange b).map R.gluing ≫ j

variable [IsAlgClosed K] {L : Type v} {A : Type w} [Group L] [MulAction L A]
  (e : L ≃* (Over.mk b ⟶ G.X)) (i : A ≃ (Over.mk b ⟶ X))
  (ha : ∀ l a, i (l • a) = D.action.act (e l) (i a))

/-- Start with coordinates on the original factors and use the refined kernel
torsor to give the quotient required for the residual product. -/
def geometricQuotient :
    ((R.geometricReduction hc b).product W (R.geometricGluing b W j)).LocalQuotient pt L A :=
  (R.geometricReduction hc b).localQuotient W (R.geometricGluing b W j)
    (e.trans (liftGroup b G.toGrp)) (i.trans (liftPoint b X)) (by
      intro l a
      change liftPoint b X (i (l • a)) =
        (Lie.pullAction b R.fine.action).act (liftGroup b G.toGrp (e l)) (liftPoint b X (i a))
      rw [R.sameAction, ha, liftPoint_act])

/-- Gluing after both refinement and base change evaluates the original map. -/
theorem geometricQuotient_glue (l : L) :
    (R.geometricQuotient hc b W j e i ha).groupMap l ≫ (R.geometricGluing b W j).hom.hom =
      liftGroup b E.toGrp (e l ≫ f.hom.hom) ≫ j.hom.hom := by
  change (liftGroup b G.toGrp (e l) ≫ ((baseChange b).map R.fine.project).hom.hom) ≫
    ((baseChange b).map R.gluing).hom.hom ≫ j.hom.hom = _
  rw [liftGroup_comp, ← Category.assoc, liftGroup_comp, Category.assoc, R.project_gluing]

end LatticeReduction.GluingRefinement
end Langlands.Ngo.Hitchin.DiscProduct
