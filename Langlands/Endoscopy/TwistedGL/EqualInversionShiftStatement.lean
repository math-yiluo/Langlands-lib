import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-! # Constant normalized operator for shifts equal across each inversion -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining

universe u v

/-- On tempered data a shift equal across every inverted pair leaves the normalized
operator unchanged when both inductions are identified by compact restriction. -/
def EqualInversionShiftStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n : ℕ) (B : BlockShape n) (π : Blocks.{u,max u v} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, s ij.1 = s ij.2) →
      (∃! A, IsNormalizedValue F ψ ν σ π 0 A) ∧
      (∃! R, IsNormalizedValue F ψ ν σ π s R) ∧
      ∀ A R, IsNormalizedValue F ψ ν σ π 0 A → IsNormalizedValue F ψ ν σ π s R →
        ∀ f, R (extendParameterEquiv π 0 s f) =
          extendParameterEquiv (permutedBlocks σ π) (permutedParameter σ 0)
            (permutedParameter σ s) (A f)

end Langlands.Endoscopy.TwistedGL
