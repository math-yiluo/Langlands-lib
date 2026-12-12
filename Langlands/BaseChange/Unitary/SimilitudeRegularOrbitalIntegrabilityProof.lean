import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrability
import Langlands.BaseChange.Unitary.SimilitudeRegularClosedOrbits
import Langlands.BaseChange.ExactNormTwistedMatching
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology

/-! # Convergence of regular orbital integrals for unramified unitary similitudes

Both kinds of regular orbit are closed (`SimilitudeModel.isClosed_range_conj` and
`UnramifiedSimilitudeDatum.isClosed_range_twistedConj`), so the orbit maps are closed embeddings
and orbit functions of Schwartz–Bruhat functions are integrable for every compatible quotient
measure. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Regular ordinary orbital integrals on the base similitude group and regular twisted orbital
integrals on the upper similitude group converge absolutely. -/
theorem unramifiedSimilitudeRegularOrbitalIntegrability
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeRegularOrbitalIntegrability D := by
  refine ⟨fun x hx f m _ hm ν hν => ?_, fun δ hδ φ m _ hm ν hν => ?_⟩
  · let := hν.regular
    exact BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding _ x
      (isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id D.base.G) continuous_id x
        (D.base.isClosed_range_conj hx))
      ν _ (SchwartzBruhat.continuous f) (SchwartzBruhat.hasCompactSupport f)
  · let := hν.regular
    exact BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding _ δ
      (isClosedEmbedding_twistedOrbitFunction_id D.action.toMonoidHom D.continuous_action δ
        (D.isClosed_range_twistedConj hδ))
      ν _ (SchwartzBruhat.continuous φ) (SchwartzBruhat.hasCompactSupport φ)

end Langlands.BaseChange.Unitary
