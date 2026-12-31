import Langlands.Endoscopy.CoTempered.MixedRectangleReduction
import Langlands.Endoscopy.CoTempered.MixedOrdinarySwapProof
import Langlands.Endoscopy.CoTempered.MixedRectanglePairs
import Langlands.Endoscopy.CoTempered.MixedQuotientAction
import Langlands.Endoscopy.CoTempered.MixedTerminalQuotient
import Langlands.Endoscopy.TwistedAubert.GLTrace

/-! # The mixed twisted trace via reversal of a cuspidal induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart MeasureTheory BaseChange
open HarmonicAnalysis TwistedAubert
universe u t l
set_option maxHeartbeats 3500000

namespace MixedOperators.RowContext

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E) {d : Fin 1 → ℕ}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- The reversal comparison on the induction determines the operator on the
ordinary Aubert image, with the sign counted on infinitesimal Weil classes. -/
theorem rectangle_terminal (rev : CuspidalReversalStatement.{u,l,u})
    (rect : RectangleQuotientsStatement.{u,l}) (k : Fin 1) {ε : ℂ}
    (hp : ∀ j, r.Parity (X j) ε) (hX : Shape (X k)) (hd : ∀ j, 0 < d j)
    (src : r.Row X) (tgt : r.Row (fun j => swapRep (X j))) :
    TerminalSign (sourceComplex r.σ r.square r.continuous src.rep src.finite src.action src.twists)
      tgt.rep tgt.action (MixedCross.sign r.lift X) := by
  let D := fieldData F E
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  obtain ⟨ρ,a,ha,hρ,hsrc,htgt⟩ := shape_rectangles r.cuspidalPart r.cuspidalPart_spec.1 hX
  have hM : (∑ i, rowLabel r.cuspidalPart (X i)) =
      Langlands.Classification.tadicMultisegment ρ 2 a ha := by
    rw [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) k, hsrc]
  have hN : (∑ i, rowLabel r.cuspidalPart (swapRep (X i))) =
      Langlands.Classification.tadicMultisegment ρ a 2 (by decide) := by
    rw [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) k, htgt]
  have hx := src.parameter.rowLabelHead r.cuspidalPart r.cuspidalPart_spec.2 hd
  have hy := tgt.parameter.rowLabelHead r.cuspidalPart r.cuspidalPart_spec.2 hd
  rw [hM] at hx
  rw [hN] at hy
  obtain ⟨W,A,B,hw,href,hA,hB,hIA,hJB,hJY⟩ :=
    rect (E := E.asPadicField (p := p)) src.pos ha ρ hρ src.rep tgt.rep hx hy
  have hcontent := congrArg (fun M => M.cuspidalContent) hM
  obtain ⟨hr,hpair,hsgn⟩ := r.word_pairs (X := X) (W := W) hp hd hρ
    (hw.trans hcontent.symm) href
  obtain ⟨hI,S,hS,T,hT,hfixS,hfixT,e,he⟩ :=
    rev (E := E.asPadicField (p := p)) r.σ r.square src.pos ha W hr hpair
      r.continuous r.ψ r.invariant
  obtain ⟨q,hq,hqS⟩ := src.normalized.quotient_action (I := W.induced) src.pos hx hA hIA S hS hfixS
  obtain ⟨q',hq',hqT⟩ := tgt.normalized.quotient_action (I := W.reverse.induced)
    tgt.pos hy hB hJB T hT hfixT
  let Z := GLComplex.pinned.{u,u,l} D r.σ r.square (∑ j,d j) r.continuous W.induced hI S hS
  let C := sourceComplex r.σ r.square r.continuous src.rep src.finite src.action src.twists
  have hs := C.support_word W src.pos q hq
  have him : C.OrdinaryImage tgt.rep tgt.irreducible :=
    mixedOrdinarySwap.{u,t,l} X k (fun j hj => absurd (Subsingleton.elim j k) hj) hX hd
      r.σ r.square r.ψ r.c r.full src tgt
  rw [hsgn]
  exact Z.comparison_of_quotient C (D.cuspidalShape W.label W.total) hs rfl q hq hqS
    W.reverse.induced tgt.rep T tgt.action tgt.irreducible him
    (hJY.all_maps T tgt.action q' hq' hqT) ((-1 : ℂ)^a) e he

end MixedOperators.RowContext

/-- Reduce the trace identity to the two ordinary quotient constructions and
the signed comparison on a paired cuspidal induction. -/
theorem mixedIrreducibleTrace_of_reversal : MixedRectangleReductionStatement.{u,t,l} := by
  intro rev rect p _ F E lift hbase d X k ε hpar hX hd σ hσ hc hlift ψW hψW c hcf src tgt
  let r : MixedOperators.RowContext.{u,t,l} F E :=
    ⟨lift,hbase,σ,hσ,hc,hlift,ψW,hψW,c,hcf⟩
  obtain ⟨B,t,hB,hdet⟩ := r.rectangle_terminal rev rect k (X := X) (ε := ε) hpar hX hd src tgt
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
  let := (fieldData F E).generalLinearT2Space (∑ j, d j)
  let := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
  let := borel (GeneralLinear (∑ j, d j) E.field)
  let : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
  intro hπ μ _ f
  let Z := MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists
  have ht : t ≠ 0 := by
    obtain ⟨v, hv, _⟩ := hdet
    rintro rfl
    exact hv rfl
  have hq := Z.resolves_comp B hB src.irreducible tgt.irreducible t ht
  have htr := Z.traceDiagram.alternating_signed μ (B.length - 1) tgt.irreducible hπ _ hq
    (glTwist σ (∑ j,d j) hσ) tgt.action.toLinearMap (Z.equivariant _) tgt.twists
    (MixedCross.sign lift X) hdet f
  exact (Z.traceDiagram.truncate μ (B.length - 1) (∑ j, d j - 1)
    (Nat.sub_le_sub_right B.length_le 1) (Z.vanishes B hB) f).trans htr

end Langlands.Endoscopy.CoTempered
