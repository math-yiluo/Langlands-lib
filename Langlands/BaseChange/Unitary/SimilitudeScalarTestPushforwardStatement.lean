import Langlands.Analysis.Local.QuotientMeasureExistenceStatement
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Haar pushforward of compactly supported tests
-/

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported

/-- For an open surjective homomorphism, every compactly supported continuous
test on the target is a Haar pushforward of one on the source. -/
def HaarTestPushforwardExists
    {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [T2Space A] [T2Space B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (f : A →ₜ* B) (μ : Measure A) (ν : Measure B) [μ.IsHaarMeasure] [ν.IsHaarMeasure] : Prop :=
  IsOpenMap f → Surjective f →
  ∃ P : C_c(A, ℂ) → C_c(B, ℂ), Surjective P ∧
    ∀ (h : C_c(A, ℂ)) (q : C(B, ℂ)),
      (∫ y, P h y * q y ∂ν) = ∫ x, h x * q (f x) ∂μ

end Langlands.QuotientIntegration
