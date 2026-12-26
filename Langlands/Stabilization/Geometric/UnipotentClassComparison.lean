import Langlands.Stabilization.Geometric.UnipotentExtensionClasses

/-! # A common place for comparison by restriction coordinates -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientCase

variable {L : OrbitalLevis A} (E : PlaceExceptions L) (s : Finset (FinitePlace F))

/-- A further finite exclusion for comparisons involving several groups. -/
def PlaceExceptions.add (E : PlaceExceptions L) (s : Finset (FinitePlace F)) : PlaceExceptions L :=
  { E with ambient := E.ambient ∪ s }

omit [DecidableEq (Place F)] in
theorem PlaceExceptions.outside_add (q : FinitePlace F) :
    q ∉ (E.add s).bad ↔ q ∉ E.bad ∧ q ∉ s := by
  rw [PlaceExceptions.outside, PlaceExceptions.outside]
  simp only [PlaceExceptions.add, Finset.mem_union]
  tauto

namespace PlaceFamily

variable (P : PlaceFamily.{u,v,w,r} F V)
    (extra : ∀ {B a}, P.member B a → Finset (FinitePlace F))

/-- The levels and auxiliary groups stay fixed when shrinking the sets
of allowed places. -/
def avoid : PlaceFamily.{u,v,w,r} F V where
  member := P.member
  places := P.places
  L := P.L
  H := P.H
  down := P.down
  exceptions c := (P.exceptions c).add (extra c)
  atPlace c q h := P.atPlace c q (((P.exceptions c).outside_add (extra c) q).mp h).1

variable {P extra} {q : FinitePlace F} {b : P.member A p}

theorem Good.outside (h : (P.avoid extra).Good q b) :
    q ∉ (P.exceptions b).bad ∧ q ∉ extra b :=
  ((P.exceptions b).outside_add (extra b) q).mp h.here

end PlaceFamily
end CoefficientCase

namespace CoefficientSystem.Resolved.PlaceData

open CoefficientCase.IdentityAuxiliaries
open CoefficientCase.IdentityAuxiliaries.SourceGeometry

variable (D : X.PlaceData V) (hi : UnipotentInductionStatement.{u,v,w,r})
    (hr : TransferRowsStatement.{u}) (hJ : JordanLocalizationStatement.{u})

/-- Allow a finite exceptional set for each group in addition to the
sets used to form the levels. Impose the comparisons before imposing
nonvanishing on the stable labels. -/
def HasClasses : Prop :=
  ∀ {B a} (b : X.AtIdentity V B a), ∃ extra : Finset (FinitePlace F),
    ∀ q ∉ extra, ∀ (h : q ∉ (D.exceptions b.member b.places).bad)
      (k : ∀ e, q ∉ ((D.family hi hr hJ).exceptions ((D.family hi hr hJ).down b e)).bad),
    ∃ G : SourceGeometry X (D.sources hi hr hJ b q h k), G.Columns q ∧
      ∀ c, Nonempty (G.ExtensionClasses q c)

variable {D hi hr hJ} (U : D.HasClasses hi hr hJ)

namespace HasClasses

def avoid : PlaceFamily.{u,v,w,r} F V :=
  (D.family hi hr hJ).avoid (fun b => (U b).choose)

variable (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (b : X.AtIdentity V A p) {q : FinitePlace F}

/-- Close the levels under direct auxiliaries, passing stability to the
comparison only when applying the transport construction. -/
def goodPlace (h : U.avoid.Good q b) : A.GoodPlaceData q := by
  have eqV := b.places
  subst V
  refine {
    newPlace := (((D.exceptions b.member b.places).outside q).mp h.outside.1).1
    contains := fun {B a} R => ∃ (c : X.AtIdentity A.V B a) (hc : U.avoid.Good q c),
      R = (D.family hi hr hJ).level hi c q hc.outside.1
    covers := ?_
    inputs := ?_
    closed := ?_
  }
  · intro a ha
    have he := ha.unique b.identity
    subst a
    exact ⟨_,b,h,rfl⟩
  · rintro B a _ ⟨c,hc,rfl⟩
    exact ⟨c.places, ((D.family hi hr hJ).atPlace c q hc.outside.1).inputs hi
      (D.ordinary hi hr hJ c q hc.outside.1)⟩
  · rintro B a _ ⟨c,hc,rfl⟩
    let k := fun e => (hc.aux e).outside.1
    obtain ⟨G,J,T⟩ := (U c).choose_spec q hc.outside.2 hc.outside.1 k
    let N := fun d => (T d).some
    exact ⟨D.aux hi c, fun e => (D.family hi hr hJ).level hi ((D.family hi hr hJ).down c e) q (k e),
      fun e => ⟨(D.family hi hr hJ).down c e,hc.aux e,rfl⟩,
      fun hs ht => ⟨G.transport hrec hs ht J (rowsOfClasses N) (addedOfClasses N hrec)⟩⟩

include U hrec in
theorem exceptionalSet (ha : A ∈ X.cases) (hv : A.V = V) :
    ∃ bad : Finset (FinitePlace F), ∀ q ∉ bad, Nonempty (A.GoodPlaceData q) := by
  by_cases h : ∃ p, A.ζ.IsUnipotentPart A.V p
  · obtain ⟨p,hp⟩ := h
    let b : X.AtIdentity V A p := ⟨ha,hv,hp⟩
    obtain ⟨bad,hb⟩ := U.avoid.common hrec b
    exact ⟨bad, fun q hq => ⟨U.goodPlace hrec b (hb q hq)⟩⟩
  · refine ⟨(D.exceptions ha hv).bad, fun q hq => ⟨?_⟩⟩
    exact {
      newPlace := (((D.exceptions ha hv).outside q).mp hq).1
      contains := fun _ => False
      covers := fun a ha => (h ⟨a,ha⟩).elim
      inputs := fun _ hf => hf.elim
      closed := fun _ hf => hf.elim
    }

end HasClasses
end CoefficientSystem.Resolved.PlaceData

namespace CoefficientSystem.Resolved

/-- The equal-level trace comparison and the one-place return via the
restriction columns give the two comparisons on every system member. -/
theorem HeckeRealization.comparisonOfClasses (M : X.HeckeRealization) (ha : A ∈ X.cases)
    (hi : UnipotentInductionStatement.{u,v,w,r})
    (hr : TransferRowsStatement.{u}) (hJ : JordanLocalizationStatement.{u})
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hrange : CoefficientRangeStatement.{u,v,w,r})
    (hvan : UnipotentVanishingStatement.{u,v,w,r,v,w,r,v,w,r,u})
    (hhecke : HeckeCoefficientComparisonStatement.{u,v,w,r})
    (hgen : InvariantGenerationStatement.{u,v,w,r})
    (hraw : UnipotentReturnStatement.{u,u,u,u})
    (htest : UnipotentTestReturnStatement.{u,v,w,r,u,u,u})
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u})
    (hgeom : ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
      (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
      RegularOrbitTranslationStatement F G Z ζ S Q z δ)
    (harch : (∀ q : FinitePlace F, Sum.inr q ∉ A.V) →
      (M.H ha).C.InvariantDescent (M.H ha).J ∧ (∀ h, (M.H ha).C.StableDescent (M.H ha).J h) ∧
      ∃ D : X.PlaceData A.V, D.HasClasses hi hr hJ) :
    A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  have hg := geometricGlobalTheoremOne_of hrec hrange hvan hhecke hgen hraw htest hweyl
    hsingle hgeom (M.H ha)
  have hcase : (M.H ha).toCase ∈ X.cases := by rw [M.eq ha]; exact ha
  have hc : (M.H ha).toCase.C.UnipotentComparison ∧ (M.H ha).toCase.C.EllipticComparison := by
    refine hg ?_ ?_
    · rintro ⟨q,hq⟩
      exact M.trace ha q hq
    · intro hn
      obtain ⟨hI,hS,D,hD⟩ := harch hn
      exact ⟨X.elliptic hcase, hI, hS, hD.exceptionalSet hrec hcase rfl⟩
  rwa [M.eq ha] at hc

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
