import Langlands.LocalFactor.ArchimedeanPresentation

/-! # Independence of the archimedean epsilon multipliers used in the lift formula -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean

universe u

/-- Any two presentations of the same Weil representation give identical epsilon
factors with the same additive character, measure and spectral parameter. -/
def ArchimedeanEpsilonInvarianceStatement : Prop :=
  (∀ (V : FiniteRepresentation.ContinuousObjects.{0,u} ComplexWeil)
    (P Q : ComplexPresentation V) (a : ℂˣ) (c : NNReal) (hc : 0 < c) (s : ℂ),
    P.epsilon a c hc s = Q.epsilon a c hc s) ∧
  (∀ (V : FiniteRepresentation.ContinuousObjects.{0,u} RealWeil)
    (P Q : RealPresentation V) (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : ℂ),
    P.epsilon a c hc s = Q.epsilon a c hc s)

end Langlands.Endoscopy.GenericIntertwining
