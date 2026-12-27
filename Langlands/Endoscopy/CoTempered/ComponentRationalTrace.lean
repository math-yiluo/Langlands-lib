import Langlands.Endoscopy.CoTempered.ComponentRationalCover
import Langlands.Endoscopy.CoTempered.ComponentRationalTopology

/-! # Twisted comparison on a rational chart and its outside scalar -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry
open scoped Classical
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open GroupScheme Aubert.General Aubert.General.RationalPointFamily Group.RelativeWeylIndexing
open Induction Geometric Support MeasureTheory
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe u u' i' r' v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} (R : RationalRealization F L.identity.toSubgroup)
    (C : IndexTwo.TerminalData D R.chart.Roots)
    {L' : LocalGroup.{u'}} {D' : IndexTwo L'.identity.toSubgroup} (O : InductionChart D D')
    (J : Finset R.chart.Roots) [Fintype (Weyl R.chart.i)]

/-- Rational placement of the opposite chart at a stable standard Levi.
The lift need only be a section of the Weyl quotient. -/
structure Geometry : Prop where
  matched : R.Matches C.family
  torus : StableTorus R C
  stable : J.map C.action.a.toEmbedding = J
  placement : ∃ lift : Weyl R.chart.i → normalizer R, (∀ w, QuotientGroup.mk (lift w) = w) ∧
    Opposite R O J lift ∧ KillsRadical R O J lift

local notation "K" => L.identity.toSubgroup

variable [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
    {B : Type i'} [Fintype B] [LinearOrder B] (C' : IndexTwo.TerminalData D' B)
    (e : B ≃ ↥(associatedSubset (system R) J))
    (I : InductionChart D D') (S : I.Splitting)
    (π' : L'.Irr.{u',max u' r'}) {d : ℕ}
    (g : Geometry R C O J)
    (he : ∀ k, inclusion (system R) J e (C'.action.a k) =
      C.action.a (inclusion (system R) J e k))
    (nest : Nested C C' (system R) J e I O)
    {U : Subgroup L.identity.toSubgroup} (opp : InductionChart.Opposed I O U)
    (hv : ∀ t, IsLimitOfCompactSubgroups (C'.U t))
    (A : Langlands.SmoothRep.{0,u,max u v} ℂ L.X)
    (E : ExactTerminal C A ((cut (system R) J).card + d))
    (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
    (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ L.X V}
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L.X Y)
    (M' : L'.AubertModels.{u',max u' r'})

include S g he nest opp hv E

/-- Compare the twisted character of the terminal object of opposite induction
with that of standard induction of the assigned Levi object. -/
theorem trace
    (terms : LabelTerms C' M' π' d (Z.levi C.action.a (cut (system R) J)) ν)
    (source : O.Matches (ComponentFamily.extension D' (L'.model π').representation)
      (A.representation.comp (K).subtype) (A.representation D.ε))
    (target : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε))
    (q : τ.Equiv (C.fullObj ((cut (system R) J).card + d) A).representation)
    (qc : Representation.Equiv (τ.comp (K).subtype) (ρ.comp (K).subtype)) :
    ComponentFamily.TraceAgreement D μ τ ρ (Z.correction D D.ε : ℂ) := by
  have h := g.matched.faceTopology
  have : SecondCountableTopology K := h.countable
  have : ∀ s, CompactSpace (LeftQuotient (C.P s)) := h.compact
  obtain ⟨lift, hl, o, k⟩ := g.placement
  obtain ⟨θ, hd, X, cover⟩ := exists_cover R C O J lift hl g.matched o k h.closed h.continuous
    h.radical (opp.positive_opposite S) g.torus g.stable
  exact trace_of_cover C C' (system R) J θ e I O S X π' hd he cover nest opp h.closed
    h.continuous h.radical hv A E Z μ ν ρ M' terms source target q qc

include μ in
/-- On simple connected fibres the outside sign holds for every connected map. -/
theorem outside
    (terms : LabelTerms C' M' π' d (Z.levi C.action.a (cut (system R) J)) ν)
    (source : O.Matches (ComponentFamily.extension D' (L'.model π').representation)
      (A.representation.comp (K).subtype) (A.representation D.ε))
    (target : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε))
    (q : τ.Equiv (C.fullObj ((cut (system R) J).card + d) A).representation)
    (qc : Representation.Equiv (τ.comp (K).subtype) (ρ.comp (K).subtype))
    (i : Representation.IsIrreducible (τ.comp (K).subtype))
    (j : Representation.IsIrreducible (ρ.comp (K).subtype)) (c : V →ₗ[ℂ] Y)
    (hc : ∀ (k : K) x, c (τ k x) = ρ k (c x)) (x : V) :
    c (τ D.ε x) = (-1 : ℂ) ^ (Z.total - Z.fixed) • ρ D.ε (c x) := by
  rw [← Z.outside D]
  exact ComponentFamily.outside_of_trace D μ
    (trace R C O J C' e I S π' g he nest opp hv A E Z μ ν ρ M' terms source target q qc)
    i j c hc x

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl.Rational
