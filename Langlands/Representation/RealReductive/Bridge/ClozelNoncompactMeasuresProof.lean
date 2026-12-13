import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactMeasuresStatement

/-! # Transport along the zero group equivalence of U(n−1,1) -/

namespace Langlands.RealReductive.Bridge

open MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.BaseChange Langlands.QuotientIntegration
open scoped Langlands.RealReductive

set_option autoImplicit false
attribute [local instance] complexGroup_borelSpace
attribute [local instance high] ClozelRealPlace.quotientMeasurableSpace
attribute [local instance] ClozelRealPlace.quotient_borelSpace

/-- The measure transport preserves both integrated traces and orbital integrals. -/
theorem clozelNoncompactMeasures : ClozelNoncompactMeasuresStatement := by
  intro n
  dsimp only
  intro μ hμ
  let e := clozelNoncompactUnitaryZeroGroupEquiv n
  let : μ.IsHaarMeasure := hμ
  refine ⟨e.isHaarMeasure_map μ, ?_, ?_⟩
  · intro P f t
    let E := e.toHomeomorph.toMeasurableEquiv
    unfold HasTraceOn HasIntegratedOperator HasTrace
    refine exists_congr fun T => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))
    let B : (clozelNoncompactUnitary n).zeroGroup → P.Space := fun g => f g • P.action g x
    change (Integrable B (μ.map E) ∧ T x = ∫ g, B g ∂(μ.map E)) ↔ _
    rw [integrable_map_equiv E B, integral_map_equiv E B]
    rfl
  intro γ c O
  let θ := MonoidHom.id (noncompactInvolution n).unitary
  let θ' := MonoidHom.id (clozelNoncompactUnitary n).zeroGroup
  let eH := twistedCentralizerEquiv e θ θ' (fun _ => rfl) γ
  let eQ := twistedOrbitQuotientEquiv e θ θ' (fun _ => rfl) γ
  let := O.haar
  let := O.rightInvariant
  obtain ⟨hc, hi⟩ := twistedOrbitalEquiv e θ θ' (fun _ => rfl) γ μ O.centralizer O.quotient O.compatible
  let m : OrbitalMeasureData (R := clozelNoncompactUnitary n) (μ.map e) (e γ) := {
    centralizer := Measure.map eH O.centralizer
    haar := eH.isHaarMeasure_map O.centralizer
    rightInvariant := isMulRightInvariant_map eH O.centralizer
    quotient := Measure.map eQ O.quotient
    compatible := hc }
  refine ⟨m, ?_, fun f => (hi (fun g => f g)).2⟩
  exact Measure.map_apply eH.continuous.measurable MeasurableSet.univ

end Langlands.RealReductive.Bridge
