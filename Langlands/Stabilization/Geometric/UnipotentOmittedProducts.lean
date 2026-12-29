import Langlands.Stabilization.Geometric.ArithmeticFlagRows
import Langlands.Stabilization.Geometric.UnipotentTransferEnlargement
import Langlands.Stabilization.Geometric.UnipotentWeylPositions
import Langlands.Stabilization.Geometric.UnipotentIndexEvaluations

/-! # Products omitted when a single finite place is removed -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {M : Setting F} {V S : Finset (Place F)}
    {D : M.Datum} {hd : M.IsEllipticRelevant D} {q : FinitePlace F}

namespace ProperClass

theorem ramified_of_same_class {N : Setting F} {d : N.Datum} {ht : N.IsEllipticRelevant d}
    (he : (⟨N,Setting.ClassesWith.mk d ht⟩ : Σ B : Setting F, B.Eell) =
      ⟨M,Setting.ClassesWith.mk D hd⟩)
    (hr : ¬ M.IsUnramifiedAt D q) : ¬ N.IsUnramifiedAt d q := by
  obtain rfl := (Sigma.mk.inj he).1
  have h : Setting.ClassesWith.mk d ht = Setting.ClassesWith.mk D hd :=
    eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨x,hx⟩ : d.Equivalent D := Quotient.exact h
  exact fun hu => hr (hu.of_isEquivalence hx)

theorem outside_of_class {e : M.EellOutside S} (he : Setting.ClassesWith.mk D hd = e.toEell) :
    M.IsUnramifiedOutside D S := by
  induction e using Quotient.inductionOn with
  | h a =>
    have ha : Setting.ClassesWith.mk a.val
        (show M.IsEllipticRelevant a.val from ⟨a.property.1,a.property.2.1⟩) =
        Setting.ClassesWith.mk D hd := he.symm
    obtain ⟨x,hx⟩ : a.val.Equivalent D := Quotient.exact ha
    exact a.property.2.2.of_isEquivalence hx

/-- The exclusion of the principal class at a quasi-split Levi survives
restriction since it is a condition on the global class. -/
theorem mem_range_enlarge_iff (h : V ⊆ S) {c : ProperClass M S}
    (hc : Setting.ClassesWith.mk D hd = c.val.toEell) :
    c ∈ Set.range (enlarge h) ↔ M.IsUnramifiedOutside D V := by
  constructor
  · rintro ⟨b,rfl⟩
    exact outside_of_class (e := b.val) (hc.trans (Setting.EellOutside.toEell_enlarge h b.val))
  · intro ho
    let e : M.EellOutside V := Setting.ClassesWith.mk (P := M.IsEllipticOutside V) D
      ⟨hd.1,hd.2,ho⟩
    have he : e.toEell = c.val.toEell := hc
    refine ⟨⟨e,fun hq d ht eq => c.property hq d ht (eq.trans he)⟩,?_⟩
    exact Subtype.ext (Setting.EellOutside.toEell_injective
      ((Setting.EellOutside.toEell_enlarge h e).trans he))

variable [DecidableEq (Place F)]

theorem mem_range_single_iff (h : V ⊆ S) (hs : S = insert (Sum.inr q) V)
    (hq : Sum.inr q ∉ V) {c : ProperClass M S}
    (hc : Setting.ClassesWith.mk D hd = c.val.toEell) :
    c ∈ Set.range (enlarge h) ↔ M.IsUnramifiedAt D q := by
  rw [mem_range_enlarge_iff h hc]
  refine ⟨fun ho => ho q hq,fun hu v hv => ?_⟩
  by_cases he : v = q
  · exact he.symm ▸ hu
  · apply outside_of_class (e := c.val) hc v
    simp [hs,he,hv]

end ProperClass

/-- Only the global representatives are needed to identify the old
positions. In particular no transfer of units at the old level is used. -/
structure ProperRepresentatives (F : Type) [Field F] [NumberField F] (S : Finset (Place F)) where
  M : Setting F
  finite : Finite (M.EellOutside S)
  rep : ∀ c : ProperClass M S, M.RealizedRepresentative c.val.toEell

def ProperRepresentatives.list (Y : ProperRepresentatives F S) :
    EllipticRepresentatives.{0,0,0,0} F where
  W := Y.M.W
  localW := Y.M.Wv
  localization := Y.M.localization
  L := Y.M.L
  Index := ProperClass Y.M S
  finite := by
    let _ := Y.finite
    infer_instance
  datum c := (Y.rep c).datum
  elliptic c := (Y.rep c).property.2
  distinct c d h := by
    apply Subtype.ext
    apply Setting.EellOutside.toEell_injective
    rw [← (Y.rep c).class_eq,← (Y.rep d).class_eq]
    exact Quotient.sound h

namespace RealizedTransfers

variable {Z : GlobalCentralTorus M.G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {E : DistributionBasis ζ S T} (Y : RealizedTransfers (S := M) E)

def properRepresentatives : ProperRepresentatives F S :=
  ⟨M,Y.finite,fun c => (Y.entry c).rep⟩

theorem list_eq : Y.properRepresentatives.list = Y.proper.reps := rfl

end RealizedTransfers

open CoefficientCase

variable [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {R : StableLevel A p S}

namespace CoefficientCase.StableLevel

structure LeviLists (R : StableLevel A p S) where
  data : WithTop R.L.Index → ProperRepresentatives F S
  group : ∀ i, (data i).M.G = (R.L.groupAt i).G
  reps : ∀ i, (data i).list = (R.X.atLevi i).C.proper.reps

namespace LeviLists

variable (Y : R.LeviLists)

def index (i : WithTop R.L.Index) :
    ProperClass (Y.data i).M S ≃ (R.X.atLevi i).C.proper.reps.Index :=
  Equiv.cast (congrArg EllipticRepresentatives.Index (Y.reps i))

/-- The residual term belongs only to quasi-split Levis. -/
abbrev Old := {z : Σ i, Option (ProperClass (Y.data i).M A.V) //
  z.2 = none → (R.L.groupAt z.1).G.toMultipleGroup.IsQuasiSplit}

def old (h : A.V ⊆ S) : Y.Old ↪ R.Position :=
  (Function.Embedding.subtype _).trans
    (Function.Embedding.sigmaMap (β := fun i => Option (ProperClass (Y.data i).M A.V))
      (β' := fun i => Option (R.X.atLevi i).C.proper.reps.Index)
      (Function.Embedding.refl (WithTop R.L.Index))
      fun i => ((ProperClass.enlarge h).trans (Y.index i).toEmbedding).optionMap)

/-- The enlarged Weyl translates exhaust exactly the positions from
the original places, provided enlargement commutes with translation
of the chosen representatives of the original Weyl orbits. -/
theorem range_productIndex (h : A.V ⊆ S) {E : LeviOrbitFamily.{0,0}} {Q : Type}
    (W : E.Actions R.Position Q) {G : Type} [Group G] [MulAction G Y.Old]
    (mark : E.Class → Y.Old)
    (reps : Function.Surjective (fun b => Quotient.mk (MulAction.orbitRel G Y.Old) (mark b)))
    (weyl : ∀ b, G ≃* (E.inner b).levis.group)
    (move : ∀ b (g : G), (W.levi b).move (weyl b g) (W.levi b).point = Y.old h (g • mark b)) :
    Set.range W.productIndex = Set.range (Y.old h) := by
  ext z
  rw [W.product_mem]
  constructor
  · rintro ⟨b,w,rfl⟩
    obtain ⟨g,rfl⟩ := (weyl b).surjective w
    exact ⟨g • mark b,(move b g).symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := reps (Quotient.mk (MulAction.orbitRel G Y.Old) a)
    have he : Quotient.mk (MulAction.orbitRel G Y.Old) a = Quotient.mk _ (mark b) := hb.symm
    obtain ⟨g,hg⟩ : a ∈ MulAction.orbit G (mark b) := Quotient.exact he
    exact ⟨b,weyl b g,(move b g).trans (congrArg (Y.old h) hg)⟩

theorem omitted (h : A.V ⊆ S) (hs : S = insert (Sum.inr q) A.V) (hq : Sum.inr q ∉ A.V)
    (L : R.Sources) (x : R.SourceIndex)
    (hx : L.position (L.parameters x) ∉ Set.range (Y.old h)) :
    ∃ i, ∃ c : ProperClass (Y.data i).M S,
      L.position (L.parameters x) = ⟨i,some (Y.index i c)⟩ ∧
      ¬ (Y.data i).M.IsUnramifiedAt ((Y.data i).rep c).datum q := by
  generalize L.parameters x = a at hx ⊢
  obtain ⟨i,a⟩ := a
  change (⟨i,a.datum⟩ : R.Position) ∉ Set.range (Y.old h) at hx
  cases he : a.datum with
  | none =>
    have ht := a.quasi
    rw [he] at ht
    apply False.elim
    apply hx
    refine ⟨⟨⟨i,none⟩,fun _ => ht⟩,?_⟩
    change (⟨i,none⟩ : R.Position) = _
    rw [he]
  | some j =>
    obtain ⟨c,rfl⟩ := (Y.index i).surjective j
    refine ⟨i,c,?_,fun hu => ?_⟩
    · change (⟨i,a.datum⟩ : R.Position) = _
      rw [he]
    · obtain ⟨b,hb⟩ := (ProperClass.mem_range_single_iff h hs hq
        ((Y.data i).rep c).class_eq).mpr hu
      refine hx ⟨⟨⟨i,some b⟩,by simp⟩,?_⟩
      change (⟨i,some (Y.index i (ProperClass.enlarge h b))⟩ : R.Position) = _
      rw [hb,he]

end LeviLists
end CoefficientCase.StableLevel

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

/-- Rows are identified by their global class. A representative used
for the measured comparison may differ from the one in the Levi list. -/
theorem offProduct (O : H.OrbitPositions R K) (L : R.Sources)
    (P : X.RawFamilies) (hR : R.Members X) (hc : ConjugacyMeasureStatement.{0})
    (Y : R.LeviLists) (h : A.V ⊆ S) (hs : S = insert (Sum.inr q) A.V) (hq : Sum.inr q ∉ A.V)
    (W : O.E.Actions R.Position (H.FlagPosition R K)) (hi : O.levi = W.productIndex)
    {G : Type} [Group G] [MulAction G Y.Old] (mark : O.E.Class → Y.Old)
    (reps : Function.Surjective (fun b => Quotient.mk (MulAction.orbitRel G Y.Old) (mark b)))
    (weyl : ∀ b, G ≃* (O.E.inner b).levis.group)
    (move : ∀ b (g : G), (W.levi b).move (weyl b g) (W.levi b).point = Y.old h (g • mark b))
    {f : A.T.space} (T : R.ConstantTerms f)
    (rows : ∀ x i (c : ProperClass (Y.data i).M S),
      L.position (L.parameters x) = ⟨i,some (Y.index i c)⟩ →
      ¬ (Y.data i).M.IsUnramifiedAt ((Y.data i).rep c).datum q →
      (T.indexFactor x).image ≠ none →
      ∃ (U : UnramifiedLeviSystem.{0,0,0}) (a : U.Pair) (m : U.Datum a)
        (B : R.ArithmeticComparison x q U a m),
        (⟨B.J.M,Setting.ClassesWith.mk B.J.D B.J.model.elliptic⟩ : Σ N : Setting F, N.Eell) =
          ⟨(Y.data i).M,c.val.toEell⟩)
    (x : R.SourceIndex) (hx : L.position (L.parameters x) ∉ Set.range O.levi) :
    Nonempty (RamifiedIntegral q (R.indexRow x).value) ∨ (T.indexFactor x).Represents none := by
  by_cases hz : (T.indexFactor x).image = none
  · right
    generalize T.indexFactor x = y at hz ⊢
    rcases y with ⟨B,g,e⟩
    change e = none at hz
    subst e
    exact .absent B g
  left
  rw [hi,Y.range_productIndex h W mark reps weyl move] at hx
  obtain ⟨i,c,he,hr⟩ := Y.omitted h hs hq L x hx
  obtain ⟨U,a,m,B,hB⟩ := rows x i c he hr hz
  rw [← ((Y.data i).rep c).class_eq] at hB
  exact ⟨B.omitted P hR hc (ProperClass.ramified_of_same_class hB hr)⟩

end CoefficientCase.IdentityAuxiliaries.OrbitPositions

end Langlands.Stabilization.Geometric
