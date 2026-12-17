import Langlands.Ngo.CameralTransferRegular
import Langlands.GroupScheme.IntegralModel.AffineComparison

/-! # Split endoscopic transfer on representing group schemes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Langlands.GroupScheme
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}
  (h : IsRootSubdatum G H)
  (M : GroupScheme (Spec (CommRingCat.of (toralInvariants k G))))
  {N : GroupScheme (Spec (CommRingCat.of (toralInvariants k H)))}

/-- Pull back from the ambient characteristic base to the endoscopic one. -/
abbrev transferPullback : GroupScheme (Spec (CommRingCat.of (toralInvariants k H))) :=
  (GroupScheme.baseChange (transferBase k h).left).obj M

/-- Points of the pullback are points over the composed structure map. -/
def transferPullbackIso :
    (transferPullback h M).affinePointFunctor ≅ transferTest k h ⋙ M.affinePointFunctor := by
  letI := transferAlgebra k h
  exact AffinePointComparison.scalarIso (toralInvariants k H) M

variable {M} (e : M.affinePointFunctor ≅ rootFunctor k G)
  (f : N.affinePointFunctor ≅ rootFunctor k H)

/-- Restriction in the root charts of the two group schemes. -/
def transferOnPoints : (transferPullback h M).affinePointFunctor ⟶ N.affinePointFunctor :=
  (transferPullbackIso h M).hom ≫ Functor.whiskerLeft (transferTest k h) e.hom ≫
    transferRoot k h ≫ f.inv

/-- Compatibility with the restriction of equivariant maps in the two charts. -/
def IsTransfer (m : transferPullback h M ⟶ N) : Prop :=
  ∀ (A : Test k H) (x : (transferPullback h M).affinePoints A),
    x ≫ m.hom.hom = (transferOnPoints h e f).app A x

variable [IsAffine M.X.left]

private theorem affine_transferPullback : IsAffine (transferPullback h M).X.left := by
  let := transferAlgebra k h
  change IsAffine (pullback M.X.hom (Spec.algebraMap (toralInvariants k G) (toralInvariants k H)))
  infer_instance

/-- The restriction rule determines the group scheme map uniquely. -/
theorem IsTransfer.unique {m n : transferPullback h M ⟶ N}
    (hm : IsTransfer h e f m) (hn : IsTransfer h e f n) : m = n := by
  have := affine_transferPullback (M := M) h
  apply AffinePointComparison.hom_ext
  intro A x
  exact (hm A x).trans (hn A x).symm

variable [IsAffine N.X.left]

/-- Transfer between affine group schemes realizing the two root subgroups. -/
def transferScheme : transferPullback h M ⟶ N := by
  have := affine_transferPullback (M := M) h
  exact AffinePointComparison.map (transferOnPoints h e f)

omit [IsAffine M.X.left] [IsAffine N.X.left] in
theorem transferOnPoints_comp : transferOnPoints h e f ≫ f.hom =
    (transferPullbackIso h M).hom ≫ Functor.whiskerLeft (transferTest k h) e.hom ≫
      transferRoot k h := by
  simp only [transferOnPoints, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem isTransfer_transferScheme : IsTransfer h e f (transferScheme h e f) := by
  have := affine_transferPullback (M := M) h
  intro A x
  exact AffinePointComparison.map_points (transferOnPoints h e f) A x

/-- Invertibility of restriction on tests over an algebra implies invertibility
    of the group scheme morphism after base change to that algebra. -/
theorem isIso_transferScheme (A : Test k H)
    (hr : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants k H) A)
      (transferRoot k h))) :
    IsIso ((GroupScheme.baseChange (Spec.algebraMap (toralInvariants k H) A)).map
      (transferScheme h e f)) := by
  have := affine_transferPullback (M := M) h
  apply AffinePointComparison.isIso_baseChange_map
  unfold transferOnPoints
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
  infer_instance

end Langlands.Ngo.Cameral
