import Langlands.Ngo.Hitchin.PicardAction
import Langlands.GroupScheme.TorsorTwistCoherence

/-! # Unit and associativity for the Picard action -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open scoped HiggsPair

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (A : StabilizerEvaluation (G := G) b χ J.toGrp)

namespace HiggsFiber

variable {W W' : Over (family X S).left} {P P' P'' : HiggsFiber X a χ h}
  {R R' L L' I : Picard X J a}

/-- The map of total spaces attached to a morphism in the fibre. -/
abbrev onBundle (v : P ⟶ P') : P.pair.bundle.X ⟶ P'.pair.bundle.X := v.hom.bundleMap.iso.hom

@[simp] lemma onBundle_id (P : HiggsFiber X a χ h) : onBundle (𝟙 P) = 𝟙 _ := rfl

lemma onBundle_comp (v : P ⟶ P') (w : P' ⟶ P'') :
    onBundle (v ≫ w) = onBundle v ≫ onBundle w := rfl

variable [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] (R P)

/-- The point of the twist represented by a frame in each factor. -/
def rep (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) : W ⟶ (P.twist A R).pair.bundle.X :=
  lift p r ≫ P.twistQuotient A R

lemma rep_natural (t : W' ⟶ W) (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) :
    t ≫ P.rep A R p r = P.rep A R (t ≫ p) (t ≫ r) := comp_lift_assoc _ _ _ _

lemma rep_field (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) :
    P.rep A R p r ≫ (P.twist A R).pair.fieldMap.hom = r ≫ P.pair.fieldMap.hom := by
  let _ := P.action A
  exact (P.twistBundle A R).lift_descend P.pair.fieldMap (P.action_field A) p r

lemma evaluate_rep (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) (j : W ⟶ (centralizer X J a).X) :
    (P.twist A R).evaluate A (P.rep A R p r) j = P.evaluate A r j := by
  apply (baseChangePointsEquiv (family X S).hom G W).injective
  rw [evaluate_spec, P.evaluate_spec]
  have hx : (P.twist A R).fieldAt (P.rep A R p r) = P.fieldAt r := by
    unfold fieldAt
    rw [P.rep_field]
  exact (Category.id_comp _).symm.trans (A.naturality (𝟙 _) _ _ _ _ _ _ _ _
    ((Category.id_comp _).trans hx) (Category.id_comp _))

lemma action_rep (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) (j : W ⟶ (centralizer X J a).X) :
    ((P.twist A R).action A).act j (P.rep A R p r) = P.rep A R p ((P.action A).act j r) := by
  let _ := P.action A
  rw [action_apply, action_apply, translate, translate, P.evaluate_rep]
  exact ((P.twistBundle A R).equivariant _ p r).symm

/-- Evaluating on the twisted pair gives exactly the residual action. -/
theorem action_twist : letI := P.action A
    (P.twist A R).action A = (P.twistBundle A R).residualAction := by
  let _ := P.action A
  let D := P.twistBundle A R
  let c : SchemeAction (centralizer X J a).toGrp (P.twist A R).pair.bundle.X := D.residualAction
  let U := (centralizer X J a).X ⊗ (P.twist A R).pair.bundle.X
  let j := fst (centralizer X J a).X (P.twist A R).pair.bundle.X
  let z := snd (centralizer X J a).X (P.twist A R).pair.bundle.X
  suffices e : ((P.twist A R).action A).act j z = c.act j z by
    apply ModObj.ext
    unfold SchemeAction.act at e
    rw [show lift j z = 𝟙 U from lift_fst_snd, Category.id_comp, Category.id_comp] at e
    exact e
  have ht : ∀ {T : Over (family X S).left} (t : T ⟶ U) (p : T ⟶ R.X)
      (r : T ⟶ P.pair.bundle.X), P.rep A R p r = t ≫ z →
      t ≫ ((P.twist A R).action A).act j z = t ≫ c.act j z := by
    intro T t p r he
    unfold SchemeAction.act
    rw [comp_lift_assoc, comp_lift_assoc, ← he]
    exact (P.action_rep A R p r (t ≫ j)).trans (D.residual_smul (t ≫ j) p r).symm
  exact D.isTwist.local_lift_ext z ht

/-- The same iterated quotient equipped with the residual action on the input. -/
private def iterated (L : Picard X J a) :
    letI := P.action A
    letI := (P.twistBundle A R).residualAction
    TwistedTorsor L (P.twistBundle A R).Q := by
  letI := P.action A
  letI := (P.twistBundle A R).residualAction
  letI := (P.twist A R).action A
  let D := (P.twist A R).twistBundle A L
  exact {
    Q := D.Q
    q := D.q
    invariant := by
      intro T j p r
      have e := D.invariant j p r
      change lift (j • p) (((P.twist A R).action A).act j r) ≫ D.q = _ at e
      let q := D.q
      exact (congrArg (fun c : SchemeAction (centralizer X J a).toGrp (P.twist A R).pair.bundle.X =>
        lift (j • p) (c.act j r) ≫ q) (P.action_twist A R).symm).trans e
    isIso_pair := D.isIso_pair
    equivariant := D.equivariant }

variable {R}

/-- Inserting a section of the unit torsor. -/
def twistUnit (s : 𝟙_ (Over (family X S).left) ⟶ I.X) : P ⟶ P.twist A I := by
  letI := P.action A
  let D := P.twistBundle A I
  exact InducedCategory.homMk ⟨D.unitHom s, D.unitHom_descend s P.pair.fieldMap (P.action_field A)⟩

/-- Comparison from twisting by a product to successive twists. -/
def twistAssoc (D : ContractedProduct R L) : P.twist A D.Q ⟶ (P.twist A L).twist A R := by
  letI := P.action A
  let U := P.twistBundle A L
  let V := P.iterated A L R
  let F := P.twistBundle A D.Q
  exact InducedCategory.homMk ⟨TwistedTorsor.associator D F U V,
    TwistedTorsor.associator_descend D F U V P.pair.fieldMap (P.action_field A)⟩

/-- The unit isomorphism with its forward map given by insertion. -/
@[simps! hom] def twistUnitIso (s : 𝟙_ (Over (family X S).left) ⟶ I.X) : P ≅ P.twist A I :=
  asIso (P.twistUnit A s)

/-- The associativity isomorphism of the Picard action. -/
@[simps! hom] def twistAssocIso (D : ContractedProduct R L) :
    P.twist A D.Q ≅ (P.twist A L).twist A R := asIso (P.twistAssoc A D)

lemma comp_twistUnit (s : 𝟙_ (Over (family X S).left) ⟶ I.X) (r : W ⟶ P.pair.bundle.X) :
    r ≫ onBundle (P.twistUnit A s) = P.rep A I (toUnit W ≫ s) r := by
  let _ := P.action A
  exact (P.twistBundle A I).comp_unitHom s r

lemma rep_twistAssoc (D : ContractedProduct R L) (p : W ⟶ R.X) (l : W ⟶ L.X)
    (r : W ⟶ P.pair.bundle.X) :
    P.rep A D.Q (lift p l ≫ D.q) r ≫ onBundle (P.twistAssoc A D) =
      (P.twist A L).rep A R p (P.rep A L l r) := by
  let _ := P.action A
  exact (Category.assoc _ _ _).trans (TwistedTorsor.lift_associator D (P.twistBundle A D.Q)
    (P.twistBundle A L) (P.iterated A L R) p l r)

variable {P}

lemma rep_twistMap (u : R ⟶ R') (v : P ⟶ P') (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X) :
    P.rep A R p r ≫ onBundle (twistMap A u v) = P'.rep A R' (p ≫ u.iso.hom) (r ≫ onBundle v) := by
  let _ := P.action A
  let _ := P'.action A
  exact (Category.assoc _ _ _).trans ((P.twistBundle A R).lift_map (P'.twistBundle A R')
    u v.hom.bundleMap (action_compatible (P := P) (Q := P') A v.hom) p r)

omit [IsAffineHom G.X.hom] in
theorem hom_ext {v w : P ⟶ P'} (he : ∀ {W : Over (family X S).left} (r : W ⟶ P.pair.bundle.X),
    r ≫ onBundle v = r ≫ onBundle w) : v = w := by
  apply InducedCategory.hom_ext
  apply HiggsPair.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  simpa only [Category.id_comp] using he (𝟙 _)

theorem twist_ext {v w : P.twist A R ⟶ P'}
    (he : ∀ {W : Over (family X S).left} (p : W ⟶ R.X) (r : W ⟶ P.pair.bundle.X),
      P.rep A R p r ≫ onBundle v = P.rep A R p r ≫ onBundle w) : v = w := by
  let _ := P.action A
  apply InducedCategory.hom_ext
  apply HiggsPair.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  apply (P.twistBundle A R).isTwist.hom_ext
  intro W p r
  exact (Category.assoc _ _ _).symm.trans ((he p r).trans (Category.assoc _ _ _))

theorem twist_product_ext (D : ContractedProduct R L) {v w : P.twist A D.Q ⟶ P'}
    (he : ∀ {W : Over (family X S).left} (p : W ⟶ R.X) (l : W ⟶ L.X) (r : W ⟶ P.pair.bundle.X),
      P.rep A D.Q (lift p l ≫ D.q) r ≫ onBundle v =
        P.rep A D.Q (lift p l ≫ D.q) r ≫ onBundle w) : v = w := by
  apply twist_ext A
  intro W z r
  apply D.local_lift_ext z
  intro W' t p l e
  rw [← Category.assoc, ← Category.assoc, rep_natural, ← e, he]

theorem twistUnit_naturality (s : 𝟙_ (Over (family X S).left) ⟶ I.X) (v : P ⟶ P') :
    P.twistUnit A s ≫ twistMap A (𝟙 I) v = v ≫ P'.twistUnit A s := by
  apply hom_ext
  intro W r
  rw [onBundle_comp, onBundle_comp, ← Category.assoc, ← Category.assoc, comp_twistUnit,
    rep_twistMap, comp_twistUnit, FppfTorsor.Hom.id_isoHom, Category.comp_id]

theorem twistAssoc_naturality (D : ContractedProduct R L) (D' : ContractedProduct R' L')
    (u : R ⟶ R') (w : L ⟶ L') (v : P ⟶ P') :
    twistMap A (D.map D' u w) v ≫ P'.twistAssoc A D' =
      P.twistAssoc A D ≫ twistMap A u (twistMap A w v) := by
  apply twist_product_ext A D
  intro W p l r
  rw [onBundle_comp, onBundle_comp, ← Category.assoc, ← Category.assoc, rep_twistMap,
    Category.assoc (lift p l), D.lift_map, rep_twistAssoc, rep_twistAssoc,
    rep_twistMap, rep_twistMap]

variable (P)

theorem twist_triangle (D : ContractedProduct R I) (s : 𝟙_ (Over (family X S).left) ⟶ I.X) :
    twistMap A (D.rightUnitHom s) (𝟙 P) ≫ P.twistAssoc A D =
      twistMap A (𝟙 R) (P.twistUnit A s) := by
  apply twist_ext A
  intro W p r
  rw [onBundle_comp, ← Category.assoc, rep_twistMap, D.comp_rightUnitHom,
    rep_twistAssoc, rep_twistMap, comp_twistUnit, FppfTorsor.Hom.id_isoHom,
    onBundle_id, Category.comp_id, Category.comp_id]

/-- The two comparisons for three Picard factors give the same morphism of pairs. -/
theorem twist_pentagon {M : Picard X J a} (D : ContractedProduct R L)
    (E : ContractedProduct D.Q M) (F : ContractedProduct L M) (U : ContractedProduct R F.Q) :
    P.twistAssoc A E ≫ (P.twist A M).twistAssoc A D =
      twistMap A (D.associator E F U) (𝟙 P) ≫ P.twistAssoc A U ≫
        twistMap A (𝟙 R) (P.twistAssoc A F) := by
  apply twist_product_ext A E
  intro W z m r
  apply D.local_lift_ext z
  intro W' t p l e
  rw [← Category.assoc, ← Category.assoc, rep_natural, comp_lift_assoc,
    ← e, onBundle_comp, onBundle_comp, onBundle_comp, ← Category.assoc,
    rep_twistAssoc, rep_twistAssoc, ← Category.assoc, rep_twistMap,
    Category.assoc (lift (lift p l ≫ D.q) _), D.lift_associator,
    ← Category.assoc, rep_twistAssoc, rep_twistMap, rep_twistAssoc,
    FppfTorsor.Hom.id_isoHom, onBundle_id, Category.comp_id, Category.comp_id]

end HiggsFiber

end Langlands.Ngo.Hitchin
