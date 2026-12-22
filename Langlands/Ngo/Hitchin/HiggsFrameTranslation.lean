import Langlands.Ngo.Hitchin.FrameTranslation
import Langlands.Ngo.Hitchin.TwistEquivalence
import Langlands.Ngo.Hitchin.FieldSpace
import Langlands.GroupScheme.TorsorSectionPatchBaseChange

/-! # Translation of relative frames for restricted Higgs pairs -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber

open DiscProduct
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P Q : HiggsFiber X a χ h)
  {W : Over (family X S).left}

/-- Evaluation is independent of the choice of bundle point with the given field. -/
lemma evaluate_eq_of_liftField (p : W ⟶ P.pair.bundle.X) (q : W ⟶ Q.pair.bundle.X)
    (e : q ≫ Q.liftField = p ≫ P.liftField) (j : W ⟶ (centralizer X J a).X) :
    Q.evaluate E q j = P.evaluate E p j := by
  apply (baseChangePointsEquiv (family X S).hom G W).injective
  rw [Q.evaluate_spec, P.evaluate_spec]
  have hx : Q.fieldAt q = P.fieldAt p := by
    unfold fieldAt
    rw [← Q.liftField_fac, ← P.liftField_fac, ← Category.assoc, e, Category.assoc]
  exact (Category.id_comp _).symm.trans (E.naturality (𝟙 _) _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans hx) (Category.id_comp _))

lemma action_liftField (j : W ⟶ (centralizer X J a).X) (p : W ⟶ P.pair.bundle.X) :
    (P.action E).act j p ≫ P.liftField = p ≫ P.liftField := by
  rw [← cancel_mono (fieldInclusion a χ h), Category.assoc, Category.assoc, P.liftField_fac,
    P.action_field]

lemma action_eq_of_liftField (p : W ⟶ P.pair.bundle.X) (q : W ⟶ Q.pair.bundle.X)
    (e : q ≫ Q.liftField = p ≫ P.liftField) (j : W ⟶ (centralizer X J a).X)
    (g : W ⟶ (familyGroup X G S).X) (eg : g • p = (P.action E).act j p) :
    g • q = (Q.action E).act j q := by
  rw [P.action_apply, translate] at eg
  have eq : g = P.evaluate E p j⁻¹ := (P.pair.bundle.simplyTransitive p _).unique eg rfl
  rw [Q.action_apply, translate, P.evaluate_eq_of_liftField E Q p q e, eq]

variable {U : Scheme.{u}} (i : U ⟶ (family X S).left)

attribute [local instance] TwistBaseChange.action

/-- Restrict the pair and its lift to the scheme of fields with prescribed parameter. -/
abbrev restrictFixed (a : Parameter X C S) (h : HiggsPair.Invariant G χ) :=
  toFixedField a χ h ⋙ QuotientObject.pullbackFunctor (familyGroup X G S) (fieldSpace a χ h) i

local notation "G₀" => familyGroup X G S
local notation "rᵢ" => restrictFixed i a h

/-- The auxiliary action on the restriction of the reference bundle. -/
@[instance_reducible] def restrictedAction : SchemeAction ((baseChange i).obj (centralizer X J a).toGrp) ((rᵢ).obj P).P.X :=
  letI := P.action E
  TwistBaseChange.action i (centralizer X J a).toGrp P.pair.bundle.X

/-- Simple transitivity on the fibres of the restricted field, on all tests. -/
def RegularOver : Prop :=
  ∀ {T : Over U} (p q : T ⟶ ((rᵢ).obj P).P.X),
    p ≫ ((rᵢ).obj P).a.hom = q ≫ ((rᵢ).obj P).a.hom →
    ∃! j : T ⟶ ((baseChange i).obj (centralizer X J a).toGrp).X, (P.restrictedAction E i).act j p = q

variable (reg : P.RegularOver E i)

/-- The actual centralizer action, with regularity needed only on the reference. -/
def regularAction : RegularAction ((rᵢ).obj P) ((baseChange i).obj (centralizer X J a).toGrp) where
  action := P.restrictedAction E i
  commute := by
    let _ := P.action E
    intro T j g p
    exact TwistedTorsor.pullback_commute (H := (centralizer X J a).toGrp) (R := P.pair.bundle) (P.action_commute E) i j g p
  fixed := by
    let _ := P.action E
    intro T j p
    exact TwistedTorsor.pullback_fixed (H := (centralizer X J a).toGrp) (R := P.pair.bundle) P.fixedField.a
      (P.action_liftField E) i j p
  transitive := reg

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] (R : Picard X J a)

lemma rep_liftField (r : W ⟶ R.X) (q : W ⟶ Q.pair.bundle.X) :
    Q.rep E R r q ≫ (Q.twist E R).liftField = q ≫ Q.liftField := by
  rw [← cancel_mono (fieldInclusion a χ h), Category.assoc, Category.assoc,
    liftField_fac, liftField_fac, Q.rep_field]

/-- Representatives for the restricted twist, computed by pulling back the
quotient map of the actual global twist. -/
def restrictedTranslation : FrameTranslation (P.regularAction E i reg) (R.pullback i)
    ((rᵢ).obj Q) ((rᵢ).obj (Q.twist E R)) where
  rep r q := lift r q ≫ binary i (Q.twistQuotient E R)
  naturality j r q := comp_lift_assoc j r q _
  field := by
    intro T r q
    apply (point i (fieldSpace a χ h) T).injective
    change point i _ T (_ ≫ (Over.pullback i).map (Q.twist E R).liftField) =
      point i _ T (q ≫ (Over.pullback i).map Q.liftField)
    rw [point_map, point_map, point_binary]
    exact Q.rep_liftField E R _ _
  equivariant := by
    let _ := Q.action E
    intro T g r q
    exact (Q.twistBundle E R).pullback_equivariant i g r q
  invariant := by
    intro T j g r p q eq eg
    have eq' := congrArg (point i (fieldSpace a χ h) T) eq
    change point i _ T (q ≫ (Over.pullback i).map Q.liftField) =
      point i _ T (p ≫ (Over.pullback i).map P.liftField) at eq'
    rw [point_map, point_map] at eq'
    have eg' := congrArg (point i P.pair.bundle.X T) eg
    let _ := P.action E
    let _ := Q.action E
    have hact : point i _ T ((P.restrictedAction E i).act j p) =
        (P.action E).act (point i (centralizer X J a).toGrp.X T j) (point i P.pair.bundle.X T p) :=
      point_smul i (centralizer X J a).toGrp P.pair.bundle.X j p
    have eg'' := (point_smul i G₀ P.pair.bundle.X g p).symm.trans (eg'.trans hact)
    apply (point i (Q.twist E R).pair.bundle.X T).injective
    rw [point_binary, point_binary, point_smul i (centralizer X J a).toGrp R.X]
    erw [point_smul i G₀ Q.pair.bundle.X g q,
      P.action_eq_of_liftField E Q _ _ eq' _ _ eg'']
    exact (Q.twistBundle E R).invariant _ _ _

/-- Restriction of global translations satisfies the naturality required by
the comparison of relative frames. -/
def naturalTranslation : NaturalTranslation (P.regularAction E i reg) (R.pullback i)
    rᵢ (twistBy E h R ⋙ rᵢ) where
  component Q := P.restrictedTranslation E Q i reg R
  comm := by
    intro Q Q' f T r q
    apply (point i (Q'.twist E R).pair.bundle.X T).injective
    change point i _ T ((lift r q ≫ binary i (Q.twistQuotient E R)) ≫
        (Over.pullback i).map (onBundle (twistMap E (𝟙 R) f))) =
      point i _ T (lift r (q ≫ (Over.pullback i).map (onBundle f)) ≫ binary i (Q'.twistQuotient E R))
    rw [point_map, point_binary, point_binary, point_map]
    have e := rep_twistMap E (𝟙 R) f (point i R.X T r) (point i Q.pair.bundle.X T q)
    rw [show (𝟙 R : R ⟶ R).iso.hom = 𝟙 _ from rfl, Category.comp_id] at e
    exact e

end Langlands.Ngo.Hitchin.HiggsFiber
