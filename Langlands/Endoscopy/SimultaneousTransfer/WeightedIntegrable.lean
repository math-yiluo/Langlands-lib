import Langlands.Endoscopy.SimultaneousTransfer.OrbitIntegrable

/-! # Integrability of character-weighted restrictions to proper orbits -/

namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration HarmonicAnalysis
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- On a proper orbit the character-weighted restriction of a Schwartz–Bruhat
function is integrable for the compatible quotient measure. -/
theorem weightedIntegrable : WeightedIntegrableStatement.{u,v} := by
  intro A _ _ _ _ _ _ _ _ X _ _ B p H h hπ dg m ω hω f
  unfold weightedOrbit
  split
  · refine orbitIntegrable H dg m (cosetOrbit B p h) hπ _ ?_ ?_
    · exact hω.mul (f.continuous.comp (hπ.continuous.comp continuous_quotient_mk'))
    · refine ⟨tsupport (f : X → ℂ), f.hasCompactSupport, ?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        change (ω x : ℂ) * f (B.conj x p) ≠ 0 → B.conj x p ∈ tsupport (f : X → ℂ)
        exact fun hx => subset_tsupport _ (right_ne_zero_of_mul hx)
  · exact integrable_zero _ _ _

end Langlands.Endoscopy.SimultaneousTransfer
