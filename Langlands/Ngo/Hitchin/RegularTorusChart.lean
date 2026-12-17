import Langlands.Ngo.Hitchin.PicardModification

/-!
# The torus chart on a regular lift

The splitting of the regular centralizer used in Ngô, Proposition 5.5.1,
is given on points with both a toral lift and an outer frame. Evaluation
of transitions in this chart commutes with restriction to a test curve.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {X : Over B} {T C : Over X.left}
  (rs : C.left.Opens) (π : T ⟶ C) (P : Over X.left)

/-- A lift over the regular open, with a frame of the splitting cover. -/
structure RegularTorusFrame (V : Over C.left) where
  b : V.left ⟶ T.left
  w : V.left ⟶ P.left
  toral : b ≫ π.left = V.hom
  regular : Set.range V.hom ⊆ rs
  outer : w ≫ P.hom = V.hom ≫ C.hom

variable {rs π P} {V W : Over C.left}

/-- Restrict both choices of lift. -/
def RegularTorusFrame.restrict (E : RegularTorusFrame rs π P V) (f : W ⟶ V) :
    RegularTorusFrame rs π P W where
  b := f.left ≫ E.b
  w := f.left ≫ E.w
  toral := by rw [Category.assoc, E.toral, Over.w]
  regular := by
    intro y hy
    apply E.regular
    obtain ⟨x, rfl⟩ := hy
    exact ⟨f.left x, by rw [← Scheme.Hom.comp_apply, Over.w]⟩
  outer := by rw [Category.assoc, E.outer, ← Category.assoc, Over.w]

variable (rs π P) (J : CommGroupScheme C.left) (M : Type v) [AddCommGroup M]

/-- A splitting of the centralizer on the framed regular locus, expressed
on points, natural under all changes of test scheme. -/
structure RegularTorusChart where
  ev : ∀ {V : Over C.left}, RegularTorusFrame rs π P V →
    ((V ⟶ J.X) ≃* (Multiplicative M →* Γ(V.left, ⊤)ˣ))
  natural : ∀ {V W : Over C.left} (E : RegularTorusFrame rs π P V) (f : W ⟶ V)
    (g : V ⟶ J.X) (χ : M),
    ev (E.restrict f) (f ≫ g) (Multiplicative.ofAdd χ) =
      Units.map f.left.appTop.hom.toMonoidHom (ev E g (Multiplicative.ofAdd χ))

variable {rs π P J M} (X) {A : Over B} (a : Parameter X C A)
  (L : Over (family X A).left)

/-- The overlap projection over the coefficient scheme on a test curve. -/
def testPieceMap (R : Over A.left) :
    (Over.map (testParameter X a R).left).obj ((Over.pullback (testCurveMap X a R).left).obj L) ⟶
      (Over.map a.left).obj L :=
  Over.homMk (Limits.pullback.fst L.hom (testCurveMap X a R).left)
    (Limits.pullback.condition_assoc (f := L.hom) (g := (testCurveMap X a R).left) a.left)

/-- Evaluate a section of the specialized group by the given torus chart. -/
def RegularTorusChart.chart (H : RegularTorusChart rs π P J M)
    (E : RegularTorusFrame rs π P ((Over.map a.left).obj L)) :
    (L ⟶ (centralizer X J a).X) ≃* (Multiplicative M →* Γ(L.left, ⊤)ˣ) :=
  (baseChangePointsEquiv a.left J.toGrp L).trans (H.ev E)

/-- The mark pulls back as a closed section and evaluation of a transition
on any piece agrees with restriction of its character values. -/
def RegularTorusChartStatement : Prop :=
  ∀ (B : Scheme.{u}) (X : Over B) [IsSeparated X.hom] (A : Over B) (T C : Over X.left)
    (rs : C.left.Opens) (π : T ⟶ C) (P : Over X.left) (J : CommGroupScheme C.left)
    (a : Parameter X C A) (x : A ⟶ X) (R : Over A.left),
    let f := (testCurveMap X a R).left
    IsClosedImmersion (mark X x) ∧
    IsPullback R.hom (mark X (testProjection A R ≫ x)) (mark X x) f ∧
    ∀ (M : Type v) [AddCommGroup M] (H : RegularTorusChart rs π P J M)
      (L : Over (family X A).left) (E : RegularTorusFrame rs π P ((Over.map a.left).obj L))
      (g : L ⟶ (centralizer X J a).X) (χ : M),
      H.chart X (testParameter X a R) ((Over.pullback f).obj L)
        (E.restrict (testPieceMap X a L R)) (testTransition X J a g R) (Multiplicative.ofAdd χ) =
      Units.map (Limits.pullback.fst L.hom f).appTop.hom.toMonoidHom
        (H.chart X a L E g (Multiplicative.ofAdd χ))

end Langlands.Ngo.Hitchin
