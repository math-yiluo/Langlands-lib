import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Representation.Whittaker.GeneralLinear

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain HarmonicAnalysis

/-- Existence of an actual generic finite component in the completion used by the local cover. -/
def KPCuspidalGenericComponentStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (r' : ℕ) (S : CuspidalOperatorRealization K r'), CuspidalPairPoles.IsTrivialOnSplitCentre S →
  ∀ (v : HeightOneSpectrum (𝓞 K))
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    Continuous ev → Continuous ev.symm →
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (π : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W)
    (ψ : UnitaryAdditiveCharacter (HeightOneSpectrum.adicAbv K v).Completion),
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp π (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧ Whittaker.IsGeneric ψ r' π

end Langlands.KazhdanPatterson
