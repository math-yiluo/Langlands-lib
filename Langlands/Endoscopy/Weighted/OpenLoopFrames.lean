import Langlands.Ngo.Hitchin.DiscTwistPoint

/-! # Evaluation of the open frame comparison on a test -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace DiscProduct
variable {S : Scheme.{u}} {W U : Over S} (j : W ⟶ U) {A B C : Over S}

/-- The original test maps to the composite test through the open. -/
def testLeg : W ⟶ (Over.map U.hom).obj (Over.mk j.left) :=
  Over.homMk (𝟙 W.left) (by change 𝟙 _ ≫ j.left ≫ U.hom = _; rw [Category.id_comp, Over.w])

/-- View a point in a pullback as a point on the original test. -/
def openValue (p : Over.mk j.left ⟶ (Over.pullback U.hom).obj A) : W ⟶ A :=
  testLeg j ≫ point U.hom A _ p

theorem openValue_map (f : A ⟶ B) (p : Over.mk j.left ⟶ (Over.pullback U.hom).obj A) :
    openValue j (p ≫ (Over.pullback U.hom).map f) = openValue j p ≫ f := by
  unfold openValue
  rw [point_map, Category.assoc]

theorem openValue_binary (f : A ⊗ B ⟶ C)
    (p : Over.mk j.left ⟶ (Over.pullback U.hom).obj A)
    (q : Over.mk j.left ⟶ (Over.pullback U.hom).obj B) :
    openValue j (lift p q ≫ binary U.hom f) = lift (openValue j p) (openValue j q) ≫ f := by
  unfold openValue
  rw [point_binary, comp_lift_assoc]

/-- The map from the test to the open, with the latter written as a mapped unit. -/
def unitLeg : W ⟶ (Over.map U.hom).obj (𝟙_ (Over U.left)) :=
  Over.homMk j.left (by change j.left ≫ 𝟙 _ ≫ U.hom = _; rw [Category.id_comp, Over.w])

theorem openValue_section (s : 𝟙_ (Over U.left) ⟶ (Over.pullback U.hom).obj A) :
    openValue j (toUnit (Over.mk j.left) ≫ s) = unitLeg j ≫ point U.hom A _ s := by
  unfold openValue point
  rw [(Over.mapPullbackAdj U.hom).homEquiv_naturality_left_symm, ← Category.assoc]
  exact congrArg (fun f => f ≫ _) (show testLeg j ≫ (Over.map U.hom).map (toUnit (Over.mk j.left)) =
    unitLeg j from Over.OverMorphism.ext (Category.id_comp _))
end DiscProduct

namespace HiggsFiber
open DiscProduct
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action
variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} {P Q N : HiggsFiber X a χ h}
  {U W : Over (family X S).left} (j : W ⟶ U)
local notation "r₀" => restrictFixed U.hom a h
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)

variable (p : Over.mk j.left ⟶ ((restrictFixed U.hom a h).obj P).P.X)
    (f : (restrictFixed U.hom a h).obj P ⟶ (restrictFixed U.hom a h).obj Q)

/-- Apply an open frame to the reference point on the test. -/
def openFrameAt : W ⟶ Q.pair.bundle.X := openValue j (p ≫ f.e.iso.hom)

theorem openFrameAt_field : openFrameAt j p f ≫ Q.liftField = openValue j p ≫ P.liftField := by
  unfold openFrameAt
  rw [← openValue_map, ← openValue_map, Category.assoc]
  exact congrArg (fun t => openValue j (p ≫ t)) f.comm

include j in
theorem regular_at_test {O : V.left.Opens} {rs : C.left.Opens}
    (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range (U.hom ≫ a.left) ⊆ rs)
    (q : W ⟶ Q.pair.bundle.X) : Set.range (Q.fieldAt q).left ⊆ O := by
  rintro _ ⟨x,rfl⟩
  apply hu
  change χ.left ((Q.fieldAt q).left x) ∈ rs
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Q.parameterAt_eq]
  change (W.hom ≫ a.left) x ∈ rs
  rw [← Over.w j, Category.assoc]
  exact hi ⟨j.left x,rfl⟩

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    [IsAffineHom ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
    [Flat ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
    [LocallyOfFinitePresentation ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
    (reg : P.RegularOver E U.hom)
    (rel : ∀ A, LocallyRelated ((restrictFixed U.hom a h).obj P) A)
    {I Z R : Picard X J a} (s : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)

local notation "F₀" => restrictedFrames E P (Over.hom U) reg rel (I := I) s

/-- Evaluate a frame comparison on the open. The torsor point is obtained
by restricting the open section after applying the open gluing frame. -/
theorem openFrameAt_compare (g : I.pullback U.hom ⟶ Z.pullback U.hom) (i : Z ⟶ R)
    (k : (r₀).obj P ⟶ (r₀).obj N) (v : Q.twist E R ⟶ N)
    (hv : (F₀).identify R Q f (g ≫ (pullbackFunctor H₀ U.hom).map i) ≫ (r₀).map v = k) :
    Q.rep E R ((unitLeg j ≫ point U.hom Z.X _ (s ≫ g.iso.hom)) ≫ i.iso.hom)
      (openFrameAt j p f) ≫ onBundle v = openFrameAt j p k := by
  have e := open_frame_apply E P Q R reg rel s f (g ≫ (pullbackFunctor H₀ U.hom).map i) p
  rw [← hv]
  unfold openFrameAt
  change _ = openValue j (p ≫ ((F₀).identify R Q f (g ≫ (pullbackFunctor H₀ U.hom).map i)).e.iso.hom ≫
    (Over.pullback U.hom).map (onBundle v))
  rw [← Category.assoc p, e, openValue_map, openValue_binary]
  change _ = (lift (openValue j ((toUnit _ ≫ s) ≫ g.iso.hom ≫ (Over.pullback U.hom).map i.iso.hom))
    (openValue j (p ≫ f.e.iso.hom)) ≫ Q.twistQuotient E R) ≫ onBundle v
  rw [← Category.assoc (toUnit _ ≫ s), openValue_map, Category.assoc (toUnit _), openValue_section]
  rfl
end HiggsFiber
end Langlands.Ngo.Hitchin
