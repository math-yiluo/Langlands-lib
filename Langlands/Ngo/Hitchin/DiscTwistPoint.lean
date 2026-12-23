import Langlands.Ngo.Hitchin.DiscPoint

/-! # Twisting on a disc and the induced puncture section -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace DiscFrames

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {R : FppfTorsor H} {P : FppfTorsor G} [ModObj H.X P.X] (D W : TwistedTorsor R P)
  (a : P.EquivariantMap Z) (ha : ∀ {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X),
    (h • p) ≫ a.hom = p ≫ a.hom)
  (b : D.Q.EquivariantMap Z) (hb : ∀ {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.X),
    (lift r p ≫ D.q) ≫ b.hom = p ≫ a.hom)

/-- Compare two quotient models, one with a field specified on representatives
and the other with its field obtained by descent. -/
def compareTwists : (⟨D.Q, b⟩ : QuotientObject G Z) ⟶ ⟨W.Q, W.descend a ha⟩ where
  e := D.map W (𝟙 R) (𝟙 P) (TwistedTorsor.Compatible.id H P)
  comm := by
    apply D.isTwist.hom_ext
    intro T r p
    change lift r p ≫ D.q ≫ (D.map W (𝟙 R) (𝟙 P) _).iso.hom ≫ (W.descend a ha).hom =
      lift r p ≫ D.q ≫ b.hom
    rw [D.lift_map_assoc, W.q_descend, lift_snd_assoc, ← Category.assoc, hb]
    exact congrArg (· ≫ a.hom) (Category.comp_id p)

include hb in
lemma compareTwists_rep {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.X) :
    (lift r p ≫ D.q) ≫ (compareTwists D W a ha b hb).e.iso.hom = lift r p ≫ W.q := by
  rw [Category.assoc]
  refine (D.lift_map W (𝟙 R) (𝟙 P) (TwistedTorsor.Compatible.id H P) r p).trans ?_
  change lift (r ≫ 𝟙 _) (p ≫ 𝟙 _) ≫ W.q = _
  rw [Category.comp_id, Category.comp_id]

end DiscFrames

namespace HiggsFiber
open DiscFrames DiscProduct
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P Q : HiggsFiber X a χ h)
  (R : Picard X J a) {U D K : Over (family X S).left} (i : K ⟶ U) (j : K ⟶ D)
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]

local notation "r₀" => restrictFixed U.hom a h
local notation "r₁" => restrictFixed D.hom a h
local notation "H₁" => Functor.obj (baseChange D.hom) (CommGroupScheme.toGrp (centralizer X J a))

/-- The possible models for the twist formed over the disc, with the
centralizer acting on the pair through its restricted action. -/
abbrev DiscTwist (D : Over (family X S).left) :=
  letI := Q.restrictedAction E D.hom
  TwistedTorsor (R.pullback D.hom) ((restrictFixed D.hom a h).obj Q).P

/-- Pull back the global quotient to obtain one disc model. -/
def pullbackTwist (D : Over (family X S).left) : Q.DiscTwist E R D :=
  letI := Q.action E
  (Q.twistBundle E R).pullback D.hom

omit [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] in
lemma disc_fixed {T : Over D.left} (z : T ⟶ (H₁).X) (q : T ⟶ ((r₁).obj Q).P.X) :
    (Q.restrictedAction E D.hom).act z q ≫ ((r₁).obj Q).a.hom = q ≫ ((r₁).obj Q).a.hom := by
  let _ := Q.action E
  exact TwistedTorsor.pullback_fixed (H := (centralizer X J a).toGrp)
    (R := Q.pair.bundle) Q.fixedField.a (Q.action_liftField E) D.hom z q

lemma disc_field {T : Over D.left} (r : T ⟶ (R.pullback D.hom).X)
    (q : T ⟶ ((r₁).obj Q).P.X) :
    (lift r q ≫ binary D.hom (Q.twistQuotient E R)) ≫ ((r₁).obj (Q.twist E R)).a.hom =
      q ≫ ((r₁).obj Q).a.hom := by
  apply (point D.hom (fieldSpace a χ h) T).injective
  change point D.hom _ T (_ ≫ (Over.pullback D.hom).map (Q.twist E R).liftField) =
    point D.hom _ T (q ≫ (Over.pullback D.hom).map Q.liftField)
  rw [point_map, point_map, point_binary]
  exact Q.rep_liftField E R _ _

/-- Twist the restricted pair using any chosen local quotient. -/
def discPair (W : Q.DiscTwist E R D) : QuotientObject.Fiber (familyGroup X G S)
    (fieldSpace a χ h) D := by
  letI := Q.restrictedAction E D.hom
  exact ⟨W.Q, W.descend ((r₁).obj Q).a (Q.disc_fixed E)⟩

/-- Comparison from the restriction of the global twist to the local twist. -/
def discComparison (W : Q.DiscTwist E R D) :
    (r₁).obj (Q.twist E R) ⟶ Q.discPair E R W := by
  letI := Q.restrictedAction E D.hom
  exact compareTwists (Q.pullbackTwist E R D) W ((r₁).obj Q).a (Q.disc_fixed E)
    ((r₁).obj (Q.twist E R)).a (Q.disc_field E R)

/-- Quotient map of the chosen local model. -/
def discQuotient (W : Q.DiscTwist E R D) :=
  letI := Q.restrictedAction E D.hom
  W.q

lemma discComparison_rep (W : Q.DiscTwist E R D) {T : Over D.left}
    (r : T ⟶ (R.pullback D.hom).X) (q : T ⟶ ((r₁).obj Q).P.X) :
    (lift r q ≫ binary D.hom (Q.twistQuotient E R)) ≫
      (Q.discComparison E R W).e.iso.hom = lift r q ≫ Q.discQuotient E R W := by
  let _ := Q.restrictedAction E D.hom
  exact compareTwists_rep (Q.pullbackTwist E R D) W ((r₁).obj Q).a (Q.disc_fixed E)
    ((r₁).obj (Q.twist E R)).a (Q.disc_field E R) r q

variable (reg : P.RegularOver E U.hom)
  [IsAffineHom ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [Flat ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj (centralizer X J a).toGrp).X.hom]
  (rel : ∀ A, LocallyRelated ((restrictFixed U.hom a h).obj P) A) {I : Picard X J a}
  (s : 𝟙_ (Over U.left) ⟶ (I.pullback U.hom).X)
  (f : (restrictFixed U.hom a h).obj P ⟶ (restrictFixed U.hom a h).obj Q) (g : I.pullback U.hom ⟶ R.pullback U.hom)

local notation "F₀" => restrictedFrames E P U.hom reg rel (I := I) s

lemma open_frame_apply {T : Over U.left} (p : T ⟶ ((r₀).obj P).P.X) :
    p ≫ ((F₀).identify R Q f g).e.iso.hom =
      lift ((toUnit T ≫ s) ≫ g.iso.hom) (p ≫ f.e.iso.hom) ≫ binary U.hom (Q.twistQuotient E R) := by
  let M := (P.regularAction E U.hom reg).models rel
  rw [Category.assoc (toUnit T)]
  exact (P.restrictedTranslation E Q U.hom reg R).framedEquiv_apply f (M _) (M _) s g p

/-- The induced puncture point is represented by the two original points
under the quotient map of any model for the twist on the disc. -/
lemma disc_frame_apply (p : Over.mk i.left ⟶ ((r₀).obj P).P.X) (W : Q.DiscTwist E R D) :
    pairPoint i j (directPair i j (Q.twist E R).fixedField ((F₀).identify R Q f g)) p ≫
      (Q.discComparison E R W).e.iso.hom =
    lift (torsorPoint i j (directTorsor i j R g) (toUnit _ ≫ s))
      (pairPoint i j (directPair i j Q.fixedField f) p) ≫ Q.discQuotient E R W := by
  have hu := point_binary_of_open i j (P := R) (Q := Q.fixedField)
    (Y := (Q.twist E R).fixedField) g f ((F₀).identify R Q f g) (Q.twistQuotient E R)
    (toUnit _ ≫ s) p (P.open_frame_apply E Q R reg rel s f g p)
  rw [hu]
  exact Q.discComparison_rep E R W _ _

end HiggsFiber
end Langlands.Ngo.Hitchin
