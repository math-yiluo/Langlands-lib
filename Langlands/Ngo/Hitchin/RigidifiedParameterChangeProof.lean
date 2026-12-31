import Langlands.Ngo.Hitchin.RigidifiedParameterChange
import Langlands.AbelianScheme.KernelBaseChange

/-! # Successive tests of a represented framed Picard functor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin
namespace RigidifiedParameterChange

/-- A marked test curve viewed over the coefficient scheme, with its
projection to the test retained for comparing restriction maps. -/
structure Datum (S Z : Scheme.{u}) where
  curve : Over S
  mark : Z ⟶ curve.left
  proj : curve.left ⟶ Z
  ext : ∀ {V : Over S} (g h : V ⟶ curve), g.left ≫ proj = h.left ≫ proj → g = h

section
variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (a : Parameter X C A) (x : A ⟶ X)

def datum : Datum C.left A.left where
  curve := Over.mk a.left
  mark := (markedTest X x).hom
  proj := projection X A
  ext {V} g h w := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact w
    · change g.left ≫ (family X A).hom = h.left ≫ (family X A).hom
      rw [← Over.w a, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ C.hom) ((Over.w g).trans (Over.w h).symm)

abbrev test (T : Over A.left) : Datum C.left T.left :=
  datum X (testParameter X a T) (testProjection A T ≫ x)

private theorem same {Z : Scheme.{u}} (b : Z ⟶ B) (f : Z ⟶ A.left) (h : f ≫ A.hom = b) :
    datum X ((Over.pullback X.hom).map (Over.homMk f h : Over.mk b ⟶ A) ≫ a)
      ((Over.homMk f h : Over.mk b ⟶ A) ≫ x) = test X a x (Over.mk f) := by
  subst b
  rfl

theorem test_test (T : Over A.left) (U : Over T.left) :
    test X (testParameter X a T) (testProjection A T ≫ x) U =
      test X a x ((Over.map T.hom).obj U) := by
  unfold test testParameter
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc]
  exact same X a x _ _ (Over.w
    (testProjection ((Over.map A.hom).obj T) U ≫ testProjection A T))

end

namespace Datum
variable {S Z W : Scheme.{u}} (J : CommGroupScheme S) (D : Datum S Z)

abbrev framed := FramedTorsor.Fiber J.toGrp D.curve (Over.mk D.mark)
abbrev classes := Quotient (isIsomorphicSetoid (D.framed J))

def thin : Prop := ∀ R L : D.framed J, Subsingleton (R ⟶ L)

def products {H : Type u} [Mul H] (p : D.classes J → H) : Prop :=
  ∀ R L : D.framed J, ∃ K : FppfTorsor.ContractedProduct R.torsor L.torsor,
    p (Quotient.mk _ (R.product L K)) = p (Quotient.mk _ R) * p (Quotient.mk _ L)

def pull {A : Datum S W} (f : A.curve ⟶ D.curve) (i : W ⟶ Z)
    (h : i ≫ D.mark = A.mark ≫ f.left) : D.classes J → A.classes J :=
  let F := FramedTorsor.restrict J.toGrp (A := Over.mk A.mark) (B := Over.mk D.mark) f i h
  Quotient.map F.obj (fun _ _ ⟨e⟩ => ⟨F.mapIso e⟩)

variable {D} {D' : Datum S Z} {A A' : Datum S W}

def change (h : D = D') : D.classes J ≃ D'.classes J := h ▸ Equiv.refl _

theorem change_pull (ha : A = A') (hd : D = D')
    (f : A.curve ⟶ D.curve) (g : A'.curve ⟶ D'.curve) (i : W ⟶ Z)
    (hf : i ≫ D.mark = A.mark ≫ f.left) (hg : i ≫ D'.mark = A'.mark ≫ g.left)
    (pf : f.left ≫ D.proj = A.proj ≫ i) (pg : g.left ≫ D'.proj = A'.proj ≫ i)
    (q : D.classes J) :
    change J ha (D.pull J f i hf q) = D'.pull J g i hg (change J hd q) := by
  subst A' D'
  obtain rfl := D.ext f g (pf.trans pg.symm)
  rfl

theorem change_products (h : D = D') {H : Type u} [Mul H] (p : D'.classes J → H)
    (hp : D'.products J p) : D.products J (fun q => p (change J h q)) := by
  subst D'
  exact hp

end Datum

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {C : Over X.left}
  {J : CommGroupScheme C.left} {a : Parameter X C A} {x : A ⟶ X}
  (E : RigidifiedRepresentation X J a x) (T : Over A.left)

local notation "a₁" => testParameter X a T
local notation "x₁" => testProjection A T ≫ x
local notation "G₁" => Functor.obj (CommGroupScheme.baseChange T.hom) E.group
local notation "push" => Over.map T.hom

private def classify (U : Over A.left) :
    (test X a x U).classes J ≃ (U ⟶ E.group.X) :=
  (E.represents.app (op U)).toEquiv.trans Equiv.ulift

private def points (U : Over T.left) :
    (test X a₁ x₁ U).classes J ≃ (U ⟶ (G₁).X) :=
  ((Datum.change J (test_test X a x T U)).trans
    (classify E ((push).obj U))).trans (baseChangePointsEquiv T.hom E.group.toGrp U).symm.toEquiv

private theorem apply_points (U : Over T.left) (q : (test X a₁ x₁ U).classes J) :
    baseChangePointsEquiv T.hom E.group.toGrp U (points E T U q) =
      classify E ((push).obj U) (Datum.change J (test_test X a x T U) q) :=
  (baseChangePointsEquiv T.hom E.group.toGrp U).apply_symm_apply _

private theorem change_natural {V U : Over T.left} (f : V ⟶ U)
    (q : (test X a₁ x₁ U).classes J) :
    Datum.change J (test_test X a x T V) ((rigidifiedClasses X J a₁ x₁).map f.op q) =
      (rigidifiedClasses X J a x).map ((push).map f).op
        (Datum.change J (test_test X a x T U) q) :=
  Datum.change_pull J (test_test X a x T V) (test_test X a x T U)
    ((parameterTests X a₁).map f) ((parameterTests X a).map ((push).map f)) f.left
    (testMark_natural X a₁ x₁ f) (testMark_natural X a x ((push).map f))
    (family_isPullback X ((Over.map ((Over.map A.hom).obj T).hom).map f)).w
    (family_isPullback X ((Over.map A.hom).map ((push).map f))).w q

private theorem points_natural {V U : Over T.left} (f : V ⟶ U)
    (q : (test X a₁ x₁ U).classes J) :
    points E T V ((rigidifiedClasses X J a₁ x₁).map f.op q) = f ≫ points E T U q := by
  apply (baseChangePointsEquiv T.hom E.group.toGrp V).injective
  rw [baseChangePointsEquiv_naturality, apply_points, apply_points, change_natural]
  exact congrArg (fun z : ULift.{u+1} ((push).obj V ⟶ E.group.X) => z.down)
    (types_congr_hom (E.represents.hom.naturality ((push).map f).op)
      (Datum.change J (test_test X a x T U) q))

private def represents : rigidifiedClasses X J a₁ x₁ ≅ (schemeYoneda T.left).obj (G₁).X :=
  NatIso.ofComponents (fun U =>
    ((points E T U.unop).trans Equiv.ulift.{u+1,u}.symm).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro q
    exact congrArg ULift.up (points_natural E T f.unop q))

private theorem points_products (U : Over T.left) :
    (test X a₁ x₁ U).products J (points E T U) := by
  have he : (test X a x ((push).obj U)).products J (classify E ((push).obj U)) :=
    E.product _
  intro R L
  obtain ⟨K, hk⟩ := Datum.change_products J (test_test X a x T U) _ he R L
  refine ⟨K, ?_⟩
  apply (baseChangePointsEquiv T.hom E.group.toGrp U).injective
  rw [map_mul, apply_points, apply_points, apply_points]
  exact hk

def model : RigidifiedRepresentation X J a₁ x₁ where
  group := G₁
  smooth := inferInstanceAs (Smooth (Limits.pullback.snd E.group.X.hom T.hom))
  represents := represents E T
  thin U := by
    change (test X a₁ x₁ U).thin J
    rw [test_test]
    exact E.thin _
  product U := points_products E T U

end RigidifiedParameterChange

theorem rigidifiedParameterChange : RigidifiedParameterChangeStatement.{u} := by
  intro B X A C J a x E T
  exact ⟨RigidifiedParameterChange.model E T, rfl⟩

end Langlands.Ngo.Hitchin
