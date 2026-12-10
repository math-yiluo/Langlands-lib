import Langlands.AlgebraicGeometry.FiniteEtale.CoverStabilizerLift
import Langlands.AlgebraicGeometry.FiniteEtale.PathPushforward

/-! # Lifting paths along a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.FiniteEtale

universe u

variable {B : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
    {s : Spec (.of Ω) ⟶ B} {t : Spec (.of Ω') ⟶ B}
    {hs : ∀ Z : Cover B, Finite (Fiber s Z)} {ht : ∀ Z : Cover B, Finite (Fiber t Z)}
    (γ : fiberFunctor s hs ≅ fiberFunctor t ht) (Y : Cover B)
    (x : Fiber s Y) (y : Fiber t Y) (hy : γ.hom.app Y x = y)

include hy in
private def pathLiftFiber (Z : Cover Y.obj.left) (z : Fiber x.left Z) : Fiber y.left Z :=
  fiberOfCompFiber y Z (γ.hom.app (compCover Y Z) (compFiber x Z z)) (by
    have h := ConcreteCategory.congr_hom (γ.hom.naturality (compCoverProj Y Z)) (compFiber x Z z)
    change γ.hom.app Y (compFiber x Z z ≫ (compCoverProj Y Z).hom) =
      γ.hom.app (compCover Y Z) (compFiber x Z z) ≫ (compCoverProj Y Z).hom at h
    rw [compFiber_comp_proj, hy] at h
    exact h.symm)

include hy in
private theorem compFiber_pathLiftFiber (Z : Cover Y.obj.left) (z : Fiber x.left Z) :
    compFiber y Z (pathLiftFiber γ Y x y hy Z z) =
      γ.hom.app (compCover Y Z) (compFiber x Z z) := by
  apply Over.OverMorphism.ext
  rfl

include hy in
private theorem pathLiftFiber_comp {Z Z' : Cover Y.obj.left} (k : Z ⟶ Z') (z : Fiber x.left Z) :
    pathLiftFiber γ Y x y hy Z' (z ≫ k.hom) = pathLiftFiber γ Y x y hy Z z ≫ k.hom := by
  apply Over.OverMorphism.ext
  change (γ.hom.app (compCover Y Z') (compFiber x Z' (z ≫ k.hom))).left =
    (γ.hom.app (compCover Y Z) (compFiber x Z z)).left ≫ k.hom.left
  rw [compFiber_comp]
  exact congrArg CommaMorphism.left
    (ConcreteCategory.congr_hom (γ.hom.naturality (compCoverMap Y k)) (compFiber x Z z))

include hy in
private theorem path_inv_eq : γ.inv.app Y y = x := by
  rw [← hy]
  exact ConcreteCategory.congr_hom (γ.hom_inv_id_app Y) x

include hy in
private def pathLiftEquiv (Z : Cover Y.obj.left) : Fiber x.left Z ≃ Fiber y.left Z where
  toFun := pathLiftFiber γ Y x y hy Z
  invFun := pathLiftFiber γ.symm Y y x (path_inv_eq γ Y x y hy) Z
  left_inv z := by
    apply Over.OverMorphism.ext
    change (γ.inv.app (compCover Y Z) (compFiber y Z (pathLiftFiber γ Y x y hy Z z))).left = z.left
    rw [compFiber_pathLiftFiber]
    exact congrArg CommaMorphism.left (ConcreteCategory.congr_hom (γ.hom_inv_id_app _) _)
  right_inv z := by
    apply Over.OverMorphism.ext
    change (γ.hom.app (compCover Y Z)
      (compFiber x Z (pathLiftFiber γ.symm Y y x (path_inv_eq γ Y x y hy) Z z))).left = z.left
    rw [compFiber_pathLiftFiber]
    exact congrArg CommaMorphism.left (ConcreteCategory.congr_hom (γ.inv_hom_id_app _) _)

variable (hx : ∀ Z : Cover Y.obj.left, Finite (Fiber x.left Z))
    (hy' : ∀ Z : Cover Y.obj.left, Finite (Fiber y.left Z))

/-- A path transports a lift `x` of its source to a lift `y` of its target. It then lifts
to a path from `x` to `y` on the total scheme of the cover. -/
def coverPathLift : fiberFunctor x.left hx ≅ fiberFunctor y.left hy' :=
  NatIso.ofComponents
    (fun Z => ObjectProperty.isoMk _ (pathLiftEquiv γ Y x y hy Z).toIso)
    (by
      intro Z Z' k
      apply ObjectProperty.hom_ext
      ext z
      exact pathLiftFiber_comp γ Y x y hy k z)

/-- The lift acts on the points of a cover of `Y` by the original path on the composite cover. -/
theorem coverPathLift_apply_left (Z : Cover Y.obj.left) (z : Fiber x.left Z) :
    ((coverPathLift γ Y x y hy hx hy').hom.app Z z).left =
      (γ.hom.app (compCover Y Z) (compFiber x Z z)).left := rfl

/-- The pushforward of the lifted path through the canonical comparisons of fibres
is the original path. -/
theorem coverPathLift_pushforward :
    fiberFunctorPullbackIso Y.obj.hom x.left s (Over.w x) hs hx ≪≫
      Functor.isoWhiskerLeft (pullbackFunctor Y.obj.hom) (coverPathLift γ Y x y hy hx hy') ≪≫
      (fiberFunctorPullbackIso Y.obj.hom y.left t (Over.w y) ht hy').symm = γ := by
  apply Iso.ext
  ext Z z
  apply Over.OverMorphism.ext
  let w := pullbackFiberEquiv Y.obj.hom x.left s (Over.w x) Z z
  have hw : compFiber x _ w ≫ (compCoverPullbackFst Y Z).hom = z := by
    apply Over.OverMorphism.ext
    exact pullbackFiberEquiv_apply_left_fst Y.obj.hom x.left s (Over.w x) Z z
  change ((coverPathLift γ Y x y hy hx hy').hom.app ((pullbackFunctor Y.obj.hom).obj Z) w).left ≫
    pullback.fst Z.obj.hom Y.obj.hom = (γ.hom.app Z z).left
  rw [coverPathLift_apply_left, ← hw]
  exact (congrArg CommaMorphism.left (ConcreteCategory.congr_hom
    (γ.hom.naturality (compCoverPullbackFst Y Z)) (compFiber x _ w))).symm

#print axioms pathLiftFiber
#print axioms compFiber_pathLiftFiber
#print axioms pathLiftFiber_comp
#print axioms path_inv_eq
#print axioms coverPathLift
#print axioms coverPathLift_apply_left
#print axioms coverPathLift_pushforward

end Langlands.AlgebraicGeometry.FiniteEtale
