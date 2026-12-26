import Langlands.Endoscopy.CoTempered.MixedIrreducibleTrace
import Langlands.Endoscopy.CoTempered.MixedOrdinarySwapProof
import Langlands.Endoscopy.TwistedAubert.SignedDescent
import Langlands.Endoscopy.TwistedAubert.GLTrace

/-! # The terminal sign of the single mixed block from its twisted character form -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart MeasureTheory BaseChange
open HarmonicAnalysis

universe u t l

/-- The ordinary Aubert swap gives a terminal sign `β` on a supporting shape. Its Euler
trace identity and the twisted character form, truncated to the same degree, determine the
signed operator on the terminal quotient as `β` and as `MixedCross.sign lift X` times
Arthur's action, so the two scalars agree. -/
theorem mixedIrreducibleSignTraceReduction :
    MixedIrreducibleSignTraceReductionStatement.{u,t,l} := by
  intro htr p _ F E lift hbase d X k ε hpar hX hd σ hσ hc hlift ψW hψW c hcf src tgt
  obtain ⟨β, -, B, t, hB, hdet⟩ := MixedOperators.ArthurRow.exists_terminalSign
    mixedOrdinarySwap.{u,t,l} k (fun j hj => absurd (Subsingleton.elim j k) hj) hX hd hcf hc
    src tgt
  refine ⟨B, t, hB, ?_⟩
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
  let := (fieldData F E).generalLinearT2Space (∑ j, d j)
  let := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
  let := borel (GeneralLinear (∑ j, d j) E.field)
  let : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
  have hadm : IsAdmissible tgt.rep.representation :=
    glFiniteLengthAdmissibility (E.asPadicField (p := p)) (fieldData F E) _ tgt.rep tgt.finite
  have e2 := htr lift hbase X k hpar hX hd σ hσ hc hlift ψW hψW c hcf src tgt hadm Measure.haar
  have hirr : (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action
      src.twists).A.representation.IsIrreducible := src.irreducible
  have hθ : ∀ g, (MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action
      src.twists).θ g = glTwist σ (∑ j, d j) hσ g := fun _ => rfl
  generalize MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action
    src.twists = Z at t hB hdet e2 hirr hθ ⊢
  have ht0 : t ≠ 0 := by
    obtain ⟨v, hv, _⟩ := hdet
    rintro rfl
    exact hv rfl
  have hq := Z.resolves_comp B hB hirr tgt.irreducible t ht0
  let θ := glTwist σ (∑ j, d j) hσ
  have hθc : Continuous θ := continuous_glTwist σ _ hσ hc
  have hθi : Function.Involutive θ := glTwist_involutive σ _ hσ
  have heq : ∀ g v, Z.traceDiagram.op (B.length - 1) (Z.traceDiagram.ρ (B.length - 1) g v) =
      Z.traceDiagram.ρ (B.length - 1) (θ g) (Z.traceDiagram.op (B.length - 1) v) := by
    intro g v
    rw [← hθ g]
    exact Z.equivariant _ g v
  have e1 := Z.traceDiagram.alternating_signed Measure.haar (B.length - 1) tgt.irreducible hadm
    _ hq θ tgt.action.toLinearMap heq tgt.twists β hdet
  have e2' : ∀ f, Z.traceDiagram.alternating Measure.haar (B.length - 1) f =
      MixedCross.sign lift X * twistedDistribution Measure.haar tgt.rep.representation hadm
        tgt.action.toLinearMap f := by
    intro f
    rw [← Z.traceDiagram.truncate Measure.haar (B.length - 1) (∑ j, d j - 1)
      (Nat.sub_le_sub_right B.length_le 1) (Z.vanishes B hB) f]
    exact e2 f
  have s1 := hq.signedOp_eq_of_trace Measure.haar hadm tgt.irreducible θ hθc hθi heq
    tgt.action tgt.twists β e1
  have s2 := hq.signedOp_eq_of_trace Measure.haar hadm tgt.irreducible θ hθc hθi heq
    tgt.action tgt.twists _ e2'
  have hβ : β = MixedCross.sign lift X := by
    obtain ⟨v, hv, _⟩ := hdet
    have hA : tgt.action ((t.comp (Z.projection (B.length - 1))) v) ≠ 0 := fun h =>
      hv (tgt.action.injective (h.trans (map_zero _).symm))
    exact smul_left_injective ℂ hA (LinearMap.congr_fun (s1.symm.trans s2) _)
  exact hβ ▸ hdet

end Langlands.Endoscopy.CoTempered
