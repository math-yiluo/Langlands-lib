import Langlands.Endoscopy.CoTempered.ComponentFixedTrace
import Langlands.Endoscopy.CoTempered.ComponentIdentityCell

/-! # Fixed Weyl filtrations for opposite induction -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open Induction Geometric Support Support.Saturation
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open BaseChange MeasureTheory HarmonicAnalysis Classical
universe g g' r' v w i i'

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  {L' : LocalGroup.{g'}}
  [LocallyCompactSpace L'.identity.toSubgroup] [NonarchimedeanGroup L'.identity.toSubgroup]
  {D' : IndexTwo L'.identity.toSubgroup}
  {ι' : Type i'} [Fintype ι'] [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix ι} (cs : CoxeterSystem N W)
  (J : Finset ι) (θ : MulAut W) (e : ι' ≃ ↥(associatedSubset cs J))
  (I O : InductionChart D D') (S : I.Splitting)
  (X : W → Finset ι → CellData L.identity.toSubgroup L'.identity.toSubgroup)

local notation "K" => L.identity.toSubgroup
local notation "K'" => L'.identity.toSubgroup

/-- Ordered double cosets with the indicated fixed cells. At the longest
representative only the group representative is prescribed. -/
def Cover : Prop :=
  ∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
    ∃ (n : ℕ) (d : OrderedDoubleCosets O.P (C.P s) n)
      (c : ↥(representatives cs J θ s) ↪ Fin n),
      (∀ j, IsFixed d C.action.θ j ↔ j ∈ Set.range c) ∧
      ∀ a, (a.val = longestRep cs J → d.representative (c a) = 1) ∧
        (a.val ≠ longestRep cs J →
          let x := X a.val (simpleImage cs a.val sᶜ ∩ J)
          d.representative (c a) = x.w ∧ Nonempty (x.AtFace C O.p O.χ s))

/-- The standard chart gives the nested parabolic at every Levi face. -/
structure Nested : Prop where
  parabolic : ∀ t, I.refinement (C'.P t) = C.P (face cs J e t)
  radical : ∀ t, I.refinement (C'.U t) = C.U (face cs J e t)
  levi : ∀ t, C.M (face cs J e t) ≤ O.P

variable (π' : L'.Irr.{g',max g' r'}) {d : ℕ} (E' : ExactTerminal C' (L'.model π') d)

/-- A stable preimage of a retained label, using the empty face for labels
outside the image of stable faces. -/
def recover (l : Finset ι) : Finset ι' :=
  let t := unlabel cs J e l
  if t.map C'.action.a.toEmbedding = t then t else ∅

theorem recover_stable (l : Finset ι) :
    (recover C' cs J e l).map C'.action.a.toEmbedding = recover C' cs J e l := by
  unfold recover
  dsimp only
  split
  · assumption
  · exact Finset.map_empty _

variable (F : W → Finset ι → Piece.{g,max g g' r'} L.identity.toSubgroup)

/-- Supply the longest grade by explicit induction in stages. -/
def pieces (w : W) (l : Finset ι) : Piece.{g,max g g' r'} (K) :=
  if w = longestRep cs J then
    I.longestPiece S C' (L'.model π') E' (recover_stable C' cs J e l)
  else F w l

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
theorem pieces_label {t : Finset ι'} (ht : t.map C'.action.a.toEmbedding = t) :
    pieces C' cs J e I S π' E' F (longestRep cs J) (label cs J e t) =
      I.longestPiece S C' (L'.model π') E' ht := by
  rw [pieces, ite_eq_left rfl]
  apply I.longestPiece_congr
  simp only [recover, unlabel_label, ht, ite_true]

omit [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] in
theorem longestModels_pieces :
    LongestModels C' cs J e π' (pieces C' cs J e I S π' E' F) I := by
  intro t ht
  dsimp only
  rw [pieces_label C' cs J e I S π' E' F ht]
  exact I.matches_directPiece S (H := C'.P t)
    (ξ := Complex.coefficientRepresentation C'.P C'.M C'.U C'.dec C'.closed
      (Langlands.SmoothRep.restrictSubgroup (K') (L'.model π')) t)
    (termExtension C' (L'.model π') ht) (termAdmissible E'.degrees t)

variable [SecondCountableTopology L.identity.toSubgroup]
  (diag : Diagram cs J C.action.a θ)
  (he : ∀ k, inclusion cs J e (C'.action.a k) = C.action.a (inclusion cs J e k))
  (cover : Cover C cs J θ O X) (nest : Nested C C' cs J e I O)
  {U : Subgroup L.identity.toSubgroup} (opp : InductionChart.Opposed I O U)
  (hc : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
  [compact : ∀ s, CompactSpace (LeftQuotient (C.P s))]
  (hp : ∀ s, Continuous (C.dec s).projection)
  (hu : ∀ s, IsLimitOfCompactSubgroups (C.U s))
  (hv : ∀ t, IsLimitOfCompactSubgroups (C'.U t))
  (A : Langlands.SmoothRep.{0,g,max g v} ℂ L.X)
  (E : ExactTerminal C A ((cut cs J).card + d))

local notation "σ" => O.sourceCoefficient (L'.model π')

include diag he cover nest opp hc hp hu hv E E' S compact in
/-- Opposite induction and the subgroup geometry supply both the orbit
filtrations and the required action on their longest grades. -/
theorem models_of_cover
    (hA : O.Matches (ComponentFamily.extension D' (L'.model π').representation)
      (A.representation.comp (K).subtype) (A.representation D.ε)) :
    ∃ Y : W → Finset ι → Piece.{g,max g g' r'} (K),
      Filtered C cs J θ A Y ∧ LongestModels C' cs J e π' Y I := by
  let := O.compact
  obtain ⟨q, hq⟩ := hA
  have eq : ∀ f x, eval O.P (σ).obj.ρ (q (A.representation D.ε f)) x =
      ((L'.model π').representation D'.ε) (eval O.P (σ).obj.ρ (q f) (C.action.θ x)) := by
    intro f x
    have h : D.conjugation.symm x = C.action.θ x := by
      apply D.conjugation.injective
      rw [D.conjugation.apply_symm_apply, C.conj, D.conjugation_conjugation]
    have hh := hq f x
    rw [h] at hh
    exact hh
  have ha : ∀ s, IsAdmissible (smoothInduced (C.P s) (coeff C A s).ρ) :=
    fun s => termAdmissible E.degrees s
  have all : ∀ w l, ∃ Y, (X w l).Models C O.p O.χ (σ) ((L'.model π').representation D'.ε) Y := by
    intro w l
    exact (X w l).exists_models C O.p O.χ (σ) ((L'.model π').representation D'.ε) (O.stable_source C)
      (O.source_action (L'.model π') C) A q eq _ (Representation.Equiv.refl _) hu ha
      (I.longestPiece S C' (L'.model π') E' (recover_stable C' cs J e l))
  choose Y hY using all
  refine ⟨pieces C' cs J e I S π' E' Y, ?_, longestModels_pieces C' cs J e I S π' E' Y⟩
  intro s hs
  obtain ⟨n, b, c, hi, hx⟩ := cover s hs
  apply Support.orbitFiltration C A s hs (hc s) (hu s)
  refine models_of_orbitMatches C A s hs (hu s) (σ) q ((L'.model π').representation D'.ε) eq (O.stable_source C) b
    O.closed (hc s) _ c hi ?_
  intro a
  have ha' := (hi _).mpr ⟨a, rfl⟩
  by_cases hw : a.val = longestRep cs J
  · have hm := (Finset.mem_filter.mp a.property).1
    rw [hw, longest_mem] at hm
    obtain ⟨t, rfl⟩ := face_range cs J e hm
    have ht := (face_stable_iff e diag he t).mp hs
    have u := opp.atLongest C' t S (nest.parabolic t) (nest.radical t) (nest.levi t)
      hs (hc _) (hp _) (hu _) (hv t)
    rw [hw, image_face, pieces_label C' cs J e I S π' E' Y ht]
    exact I.models_longestData S C C' 1 t O.p O.χ (σ) ((L'.model π').representation D'.ε) (O.stable_source C)
      (O.source_action (L'.model π') C) (L'.model π') E' (Representation.Equiv.refl _)
      (O.source_identity (L'.model π') C) hu ht u b (c a) ((hx a).1 hw) ha'
  · obtain ⟨hw', ⟨u⟩⟩ := (hx a).2 hw
    rw [pieces, ite_eq_right hw]
    exact hY _ _ u b (c a) hw' ha'

variable (Z : CenterRanks) (μ : Measure L.identity.toSubgroup) [μ.IsHaarMeasure]
    (ν : Measure L'.identity.toSubgroup) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ L.X V}
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L.X Y)
    (M' : L'.AubertModels.{g',max g' r'})

include diag he cover nest opp hc hp hu hv E S compact in
/-- Compare the outside operators for opposite source and standard target
using the assigned label on the inducing Levi. -/
theorem trace_of_cover
    (terms : LabelTerms C' M' π' d (Z.levi C.action.a (cut cs J)) ν)
    (source : O.Matches (ComponentFamily.extension D' (L'.model π').representation)
      (A.representation.comp (K).subtype) (A.representation D.ε))
    (target : I.Matches (ComponentFamily.extension D' (M'.sharp π').representation)
      (ρ.comp (K).subtype) (ρ D.ε))
    (q : τ.Equiv (C.fullObj ((cut cs J).card + d) A).representation)
    (qc : Representation.Equiv (τ.comp (K).subtype) (ρ.comp (K).subtype)) :
    ComponentFamily.TraceAgreement D μ τ ρ (Z.correction D D.ε : ℂ) := by
  obtain ⟨E₀, rank, _, outer, compute⟩ := terms
  obtain ⟨F₀, filtered, models⟩ := models_of_cover C C' cs J θ e I O S X π' E₀ diag he
    cover nest opp hc hp hu hv A E source
  exact trace_of_models C Z μ C' M' d ν cs J θ e ρ A π' F₀ I diag he E E₀ rank compute
    outer filtered models target q qc

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
