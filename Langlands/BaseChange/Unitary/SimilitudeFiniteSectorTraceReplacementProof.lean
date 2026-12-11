import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

/-! # Finite-sector replacement for similitude traces -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- Absorb the global comparison scalar into the lower spectral coefficients. -/
theorem similitudeFiniteSectorTraceReplacement
    (traceF : SchwartzBruhat E.base.G → ℂ) (traceL : SchwartzBruhat E.upper.G → ℂ)
    (c : ℂ) : SimilitudeFiniteSectorTraceReplacement E traceF traceL c := by
  intro hReplace JF JL hσ hPairs t hNormalized hTraceF hTraceL hElementary f φ hNorm
  obtain ⟨hJF, hJL, _, hPairs⟩ := hPairs
  obtain ⟨hIrredF, hIrredL, hDistinctF, hDistinctL, hGenerator⟩ := hNormalized
  have hSum := hReplace (Fin t.lowerCount) (Fin t.upperCount) t.lower t.upper
    (fun i => c * t.lowerCoefficient i) t.upperCoefficient hIrredF hIrredL
    hDistinctF hDistinctL hGenerator t.lowerAdmissible t.upperAdmissible hσ
  have hResult := hSum (by
    intro p hp hoF hoL
    obtain ⟨_, _, hMemF, hMemL, _⟩ := hPairs p hp
    have h := hElementary p hp hoF hoL
    rw [hTraceF _ hMemF, hTraceL _ hMemL] at h
    simpa only [Finset.mul_sum, mul_assoc] using h.symm) f φ hNorm
  have hF := Hecke.TestFunction.biInvariant_antitone hJF hJF hNorm.1
  have hL := Hecke.TestFunction.biInvariant_antitone hJL hJL hNorm.2.1
  rw [hTraceF f hF, hTraceL φ hL]
  simpa only [Finset.mul_sum, mul_assoc] using hResult.symm

end Langlands.BaseChange.Unitary
