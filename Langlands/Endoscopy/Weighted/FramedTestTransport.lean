import Langlands.Endoscopy.Weighted.MarkedParameterTest
import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor

/-! # Transporting open frames and their evaluations along a test automorphism -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace FramedTorsor
variable {S : Scheme.{u}} (G : GroupScheme S) {V : Over S} {U : Over V.left}
local notation "H₀" => Functor.obj (GroupScheme.baseChange V.hom) G

private theorem restrictClasses_identity (f : V ⟶ V) (i : U.left ⟶ U.left)
    (hi : i ≫ U.hom = U.hom ≫ f.left) (hf : f = 𝟙 _) (he : i = 𝟙 _) (P : Fiber G V U) :
    (restrictObj G f i hi P).cls = P.cls := by
  subst f i
  exact cls_eq (restrictId G P)

private theorem restrictClasses_cancel (f g : V ⟶ V) (i j : U.left ⟶ U.left)
    (hi : i ≫ U.hom = U.hom ≫ f.left) (hj : j ≫ U.hom = U.hom ≫ g.left)
    (hf : f ≫ g = 𝟙 _) (he : i ≫ j = 𝟙 _) (t : Classes H₀ U) :
    restrictClasses G f i hi (restrictClasses G g j hj t) = t := by
  obtain ⟨P,rfl⟩ := cls_surjective t
  exact (cls_eq (restrictComp G f i hi g j hj P)).trans
    (restrictClasses_identity G _ _ _ hf he P)

variable (e : V ≅ V) (d : U.left ≅ U.left) (w : d.hom ≫ U.hom = U.hom ≫ e.hom.left)

private theorem inverse_square (w : d.hom ≫ U.hom = U.hom ≫ e.hom.left) :
    d.inv ≫ U.hom = U.hom ≫ e.inv.left := by
  rw [← cancel_epi d.hom, Iso.hom_inv_id_assoc, ← Category.assoc, w,
    Category.assoc, Over.hom_left_inv_left, Category.comp_id]

section
variable [IsCommMonObj ((GroupScheme.baseChange V.hom).obj G).X]
    [IsAffineHom ((GroupScheme.baseChange V.hom).obj G).X.hom]

/-- Restrict framed classes along automorphisms of the base and of the framing scheme. -/
def restrictClassesEquiv : Classes H₀ U ≃* Classes H₀ U where
  toFun := restrictClasses G e.hom d.hom w
  invFun := restrictClasses G e.inv d.inv (inverse_square e d w)
  left_inv := restrictClasses_cancel G _ _ _ _ _ _ e.inv_hom_id d.inv_hom_id
  right_inv := restrictClasses_cancel G _ _ _ _ _ _ e.hom_inv_id d.hom_inv_id
  map_mul' := restrictClasses_mul G _ _ _

theorem restrictClassesEquiv_cls (P : Fiber G V U) :
    restrictClassesEquiv G e d w P.cls = (restrictObj G e.hom d.hom w P).cls := rfl
end

/-- Restrict a frame to a smaller test by precomposition. -/
def evaluateFrame {Z : Over V.left} (j : Z ⟶ U) (P : Fiber G V U) : Fiber G V Z :=
  ⟨P.torsor, j ≫ P.frame⟩

theorem restrict_evaluateFrame {Z : Over V.left} (j : Z ⟶ U) (i : Z.left ⟶ Z.left)
    (hi : i ≫ Z.hom = Z.hom ≫ e.hom.left) (hj : i ≫ j.left = j.left ≫ d.hom)
    (P : Fiber G V U) :
    restrictObj G e.hom i hi (evaluateFrame G j P) =
      evaluateFrame G j (restrictObj G e.hom d.hom w P) := by
  apply congrArg (FramedTorsor.mk ((FppfTorsor.reindex G e.hom).obj P.torsor))
  apply frame_ext G e.hom (P := P.torsor)
  change (restrictObj G e.hom i hi (evaluateFrame G j P)).frame.left ≫
      FppfTorsor.projection G e.hom (evaluateFrame G j P).torsor =
    (j ≫ (restrictObj G e.hom d.hom w P).frame).left ≫ FppfTorsor.projection G e.hom P.torsor
  rw [restrictObj_projection, Over.comp_left, Category.assoc, restrictObj_projection]
  change i ≫ (j ≫ P.frame).left = _
  rw [Over.comp_left, ← Category.assoc, hj, Category.assoc]

end FramedTorsor

namespace DiscProduct
open FramedTorsor
variable {B : Scheme.{u}} {X A S : Over B} {C : Over X.left} {J : CommGroupScheme C.left}
    {a : Parameter X C A} {x : A ⟶ X} (Y : RigidifiedRepresentation X J a x)
    (f : S ⟶ A) (r : S ≅ S) (hr : r.hom ≫ f = f)
local notation "c₀" => CategoryTheory.Functor.map (Over.pullback X.hom) f ≫ a
local notation "Z₀" => markedTest X (f ≫ x)
local notation "V₀" => Over.mk (Over.Hom.left (c₀))

/-- The automorphism on the parameter test, now viewed over the parameter scheme. -/
def testShift : Over.mk f.left ≅ Over.mk f.left :=
  Over.isoMk ((Over.forget _).mapIso r) (congrArg (·.left) hr)

/-- The automorphism of the curve family over the coefficient scheme. -/
def testCurveShift (b : Parameter X C A) :
    Over.mk ((Over.pullback X.hom).map f ≫ b).left ≅
      Over.mk ((Over.pullback X.hom).map f ≫ b).left :=
  Over.isoMk ((Over.forget _).mapIso ((Over.pullback X.hom).mapIso r)) (by
    change ((Over.pullback X.hom).map r.hom).left ≫ ((Over.pullback X.hom).map f ≫ b).left =
      ((Over.pullback X.hom).map f ≫ b).left
    rw [← Over.comp_left, ← Category.assoc, ← Functor.map_comp, hr])

local notation "e₀" => testCurveShift f r hr a

theorem testCurveShift_mark (b : Parameter X C A) (y : A ⟶ X) :
    r.hom.left ≫ (markedTest X (f ≫ y)).hom =
      (markedTest X (f ≫ y)).hom ≫ (testCurveShift f r hr b).hom.left := by
  induction f using parameterTestRec with
  | step W => exact testMark_natural X b y (testShift (testProjection A W) r hr).hom

theorem framedPoint_shift (P : rigidifiedPicard X J c₀ (f ≫ x)) :
    framedPoint Y f (@restrictObj _ J.toGrp V₀ V₀ Z₀ Z₀ (e₀).hom
        r.hom.left (testCurveShift_mark f r hr a x) P) =
      (testShift f r hr).hom ≫ framedPoint Y f P := by
  induction f using parameterTestRec with
  | step W => exact Y.point_natural (testShift (testProjection A W) r hr).hom P

/-- Evaluating an open frame after pullback acts on the representing point by precomposition. -/
theorem framedPoint_shift_open {U : Over (family X S).left} [Mono U.hom]
    (d : U.left ≅ U.left) (w : d.hom ≫ U.hom = U.hom ≫ (e₀).hom.left)
    (j : Z₀ ⟶ U) (P : FramedTorsor (centralizer X J c₀).toGrp U) :
    framedPoint Y f (evaluateFrame J.toGrp (V := V₀) j (restrictObj J.toGrp (e₀).hom d.hom w P)) =
      (testShift f r hr).hom ≫ framedPoint Y f (evaluateFrame J.toGrp (V := V₀) j P) := by
  have h := testCurveShift_mark f r hr a x
  have hj : r.hom.left ≫ j.left = j.left ≫ d.hom := by
    rw [← cancel_mono U.hom, Category.assoc, Over.w, h, Category.assoc, w,
      ← Category.assoc, Over.w]
  rw [← restrict_evaluateFrame J.toGrp e₀ d w j r.hom.left h hj P]
  exact framedPoint_shift Y f r hr _

end DiscProduct
end Langlands.Ngo.Hitchin
