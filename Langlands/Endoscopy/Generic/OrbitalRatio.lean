import Langlands.Endoscopy.Tempered.CycleDescentStatement

/-! # Twisted orbital integrals with a common transported centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory TraceFormula QuotientIntegration Tempered BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g

/-- The product of a centralizer volume and an orbital integral is independent
of the centralizer normalization. Compare two orbit parameters after conjugation. -/
def OrbitalRatioStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (θ : G →* G) (y z p q : G)
    (M : Measure (twistedCentralizer θ y)) (N : Measure (twistedCentralizer θ z))
    (Q : Measure (LeftQuotient (twistedCentralizer θ y)))
    (R : Measure (LeftQuotient (twistedCentralizer θ z))) (f h : G → ℂ) (c : ℂ),
    Continuous θ → IsCentralizerNormalized θ y μ M Q → IsCentralizerNormalized θ z μ N R →
    twistedCentralizer θ (twistedConj θ p y) = twistedCentralizer θ (twistedConj θ q z) →
    (∀ k, h (twistedConj θ k (twistedConj θ q z)) = c * f (twistedConj θ k (twistedConj θ p y))) →
    ∀ W : Set G, (N.real {a | q⁻¹ * a.val * q ∈ W} : ℂ) * twistedOrbitalIntegral θ z R h =
      c * ((M.real {a | p⁻¹ * a.val * p ∈ W} : ℂ) * twistedOrbitalIntegral θ y Q f)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.OrbitalRatioStatement
