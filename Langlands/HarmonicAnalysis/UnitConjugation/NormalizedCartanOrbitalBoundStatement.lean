import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant

/-! # Boundedness of discriminant-normalized Cartan orbital integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory QuotientIntegration

universe u v

/-- Harish-Chandra's normalized orbital integral bound on a fixed Cartan of
the Lie algebra of the unit group of a finite-dimensional semisimple local algebra. -/
def NormalizedCartanOrbitalBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ x ∈ regularSet F A,
      let C := Subalgebra.centralizer F ({x} : Set A)
      let H := conjugationCentralizer x
      ∀ (hC : ∀ c d : C, c * d = d * c) [MeasurableSpace (LeftQuotient H)]
        [BorelSpace (LeftQuotient H)] (μG : Measure Aˣ) [μG.IsHaarMeasure]
        (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)), IsCompatible H μG μH ν →
        ∀ f : SchwartzBruhat A, ∃ b : ℝ, 0 ≤ b ∧ ∀ y : C, (y : A) ∈ regularSet F A →
          Real.sqrt (LinearHaarScaling.Internal.absE (adjointEta F (y : A))).toReal *
            ‖∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν‖ ≤ b

end Langlands.HarmonicAnalysis.UnitConjugation
