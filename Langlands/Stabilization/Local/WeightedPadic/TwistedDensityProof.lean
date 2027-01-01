import Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitalDensity
import Langlands.Stabilization.Local.WeightedPadic.TwistedSingularOrbitalProof

/-! # Density of regular twisted orbital integrals and vanishing of tempered traces -/

namespace Langlands.Stabilization.Local.WeightedPadic

/-- The full regular orbital integrals detect vanishing against every
distribution with the prescribed twisted covariance. -/
theorem twistedDensity : TwistedDensityStatement :=
  twistedDensity_of_singular twistedSingularOrbital

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

/-- A test in the normalized regular orbital kernel has zero tempered traces. -/
theorem trace_eq_zero_of_normalized_eq_zero
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    (hM : AdmissibleCharacter M) (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ p : Regular M.α, M.D.normalized M.d p f = 0) (τ : TemperedOmega.{u} M) :
    τ.trace f = 0 :=
  trace_eq_zero_of_singular twistedSingularOrbital M hM f hf τ

end Langlands.Stabilization.Local.WeightedPadic
