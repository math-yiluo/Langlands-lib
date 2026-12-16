import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.AbelianScheme.KernelBaseChange

/-!
# The action on the pullback of an invariant morphism

For the twisted toral map, this constructs the relative Weyl action on the
cameral cover of a family of curves, as used in Ngô §5.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.SchemeAction

variable {S : Scheme.{u}} {W : GroupScheme S} {T C U : Over S}
    (ρ : SchemeAction W T) (π : T ⟶ C) (a : U ⟶ C)

/-- Invariance on all test schemes over the original base. -/
def IsInvariant : Prop :=
  ∀ (R : Over S) (w : R ⟶ W.X) (t : R ⟶ T), ρ.act w t ≫ π = t ≫ π

namespace InvariantPullback

/-- The pullback viewed over the domain of `a`. -/
abbrev cover : Over U.left := Over.mk (pullback.snd π.left a.left)

/-- The first projection over the original base. -/
def proj : (Over.map U.hom).obj (cover π a) ⟶ T :=
  Over.homMk (pullback.fst π.left a.left) (by
    change pullback.fst π.left a.left ≫ T.hom = pullback.snd π.left a.left ≫ U.hom
    rw [← Over.w π, ← Category.assoc, pullback.condition, Category.assoc, Over.w a])

variable {R : Over U.left}

/-- Forget the point of `U` in a point of the pullback. -/
def project (z : R ⟶ cover π a) : (Over.map U.hom).obj R ⟶ T :=
  (Over.map U.hom).map z ≫ proj π a

theorem project_injective : Function.Injective (project π a (R := R)) := by
  intro z z' h
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun f => f.left) h
  · exact (Over.w z).trans (Over.w z').symm

variable (hπ : ρ.IsInvariant π)

/-- The action on the pullback, defined by translating the first projection. -/
def hom : ((baseChange U.hom).obj W).X ⊗ cover π a ⟶ cover π a := by
  let V := ((baseChange U.hom).obj W).X ⊗ cover π a
  let w := baseChangePointsEquiv U.hom W V (fst _ _)
  let z : V ⟶ cover π a := snd _ _
  let t := project π a z
  have ht : (ρ.act w t).left ≫ π.left = V.hom ≫ a.left := by
    have e := congrArg (fun f => f.left) (hπ _ w t)
    refine e.trans ?_
    change (z.left ≫ pullback.fst π.left a.left) ≫ π.left = V.hom ≫ a.left
    rw [Category.assoc, pullback.condition, ← Category.assoc, show
      z.left ≫ pullback.snd π.left a.left = V.hom from Over.w z]
  exact Over.homMk (pullback.lift _ _ ht) (pullback.lift_snd _ _ _)

theorem project_hom (w : R ⟶ ((baseChange U.hom).obj W).X) (z : R ⟶ cover π a) :
    project π a (lift w z ≫ hom ρ π a hπ) =
      ρ.act (baseChangePointsEquiv U.hom W R w) (project π a z) := by
  have h : project π a (hom ρ π a hπ) =
      ρ.act (baseChangePointsEquiv U.hom W _ (fst _ _)) (project π a (snd _ _)) := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  unfold project at h ⊢
  rw [Functor.map_comp, Category.assoc, h, ρ.naturality,
    ← baseChangePointsEquiv_naturality, lift_fst, ← Category.assoc,
    ← Functor.map_comp, lift_snd]

end InvariantPullback

open InvariantPullback

/-- Pull back an invariant map. The group acts through its base change to
`U`, fixing the projection to `U` and translating the `T` component. -/
@[instance_reducible]
def invariantPullback (hπ : ρ.IsInvariant π) :
    SchemeAction ((baseChange U.hom).obj W) (cover π a) :=
  schemeActionOfPointLaws (InvariantPullback.hom ρ π a hπ)
    (by
      intro R z
      apply project_injective π a
      rw [project_hom, map_one, act_one])
    (by
      intro R w w' z
      apply project_injective π a
      rw [project_hom, map_mul, act_mul, project_hom, project_hom])

theorem invariantPullback_act (hπ : ρ.IsInvariant π) {R : Over U.left}
    (w : R ⟶ ((baseChange U.hom).obj W).X) (z : R ⟶ cover π a) :
    project π a ((ρ.invariantPullback π a hπ).act w z) =
      ρ.act (baseChangePointsEquiv U.hom W R w) (project π a z) :=
  project_hom ρ π a hπ w z

end Langlands.GroupScheme.SchemeAction
