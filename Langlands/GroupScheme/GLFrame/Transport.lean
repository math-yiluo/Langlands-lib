import Langlands.GroupScheme.GLFrame.Realization
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.TorsorChangeGroup

/-! # Pullback of frames along ring homomorphisms -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.GLFrame

variable {R S T U : CommRingCat.{u}} {r : ℕ}

/-- The canonical comparison of the structure groups. -/
abbrev groupIso (f : R ⟶ S) (r : ℕ) :
    (baseChange (Spec.map f)).obj (group R r) ≅ group S r :=
  GeneralLinear.baseChangeIso (Fin r) (Spec.map f)

/-- Pull back a torsor and use the general linear group over the new base. -/
def pull (f : R ⟶ S) (r : ℕ) : Torsor R r ⥤ Torsor S r :=
  FppfTorsor.pullbackFunctor (group R r) (Spec.map f) ⋙
    FppfTorsor.changeGroupFunctor (groupIso f r)

/-- View a point over the composite test as a point of the pullback. -/
def rebasePoint {X : Torsor R r} (f : R ⟶ S) (j : S ⟶ U) (x : Point X (f ≫ j)) :
    Point ((pull f r).obj X) j :=
  Over.homMk (pullback.lift x.left (Spec.map j) ((Over.w x).trans (Spec.map_comp f j)))
    (pullback.lift_snd _ _ _)

/-- Pull a point back along a commutative square of affine tests. -/
def liftPoint {X : Torsor R r} (f : R ⟶ S) {i : R ⟶ T} (j : S ⟶ U) (g : T ⟶ U)
    (h : i ≫ g = f ≫ j) (x : Point X i) : Point ((pull f r).obj X) j :=
  Over.homMk (pullback.lift (Spec.map g ≫ x.left) (Spec.map j) (by
    rw [Category.assoc, Over.w]
    exact (Spec.map_comp i g).symm.trans ((congrArg Spec.map h).trans (Spec.map_comp f j))))
    (pullback.lift_snd _ _ _)

/-- The corresponding scalar extension of a chosen frame. -/
def liftFrame {P : Projective R r} (f : R ⟶ S) {i : R ⟶ T} (j : S ⟶ U) (g : T ⟶ U)
    (h : i ≫ g = f ≫ j) (x : Frame P i) : Frame ((extend f r).obj P) j :=
  rebase P f j (h ▸ restrict g x)

/-- The comparison with scalar extension, including its effect on a chosen section. -/
structure Transport (F : Realization.{u} r) where
  iso : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S),
    F.functor R ⋙ pull f r ≅ extend f r ⋙ F.functor S
  rebase_point : ∀ {R S U : CommRingCat.{u}} (P : Projective R r) (f : R ⟶ S) (j : S ⟶ U)
    (x : Point ((F.functor R).obj P) (f ≫ j)),
    F.point ((extend f r).obj P) j
      (rebasePoint f j x ≫ (schemeIso ((iso f).hom.app P)).hom) =
        rebase P f j (F.point P (f ≫ j) x)
  point : ∀ {R S T U : CommRingCat.{u}} (P : Projective R r)
    (f : R ⟶ S) (i : R ⟶ T) (j : S ⟶ U) (g : T ⟶ U) (h : i ≫ g = f ≫ j)
    (x : Point ((F.functor R).obj P) i),
    F.point ((extend f r).obj P) j
      (liftPoint f j g h x ≫ (schemeIso ((iso f).hom.app P)).hom) =
        liftFrame f j g h (F.point P i x)

/-- Every realization of frames admits the pointwise scalar extension comparison. -/
def TransportStatement : Prop :=
  ∀ (r : ℕ) (F : Realization.{u} r), Nonempty (Transport F)

end Langlands.GroupScheme.GLFrame
