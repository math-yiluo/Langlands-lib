import Langlands.Endoscopy.Generic.SignedGermOrbits
import Langlands.Endoscopy.Generic.SignedRank
import Langlands.Endoscopy.Tempered.OrbitalTransferStatement

/-! # An invariant nilpotent fiber for the signed twist -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction
universe h

/-- Finitely many nilpotent orbits and convergent quotient orbital integrals
supply a full invariant fiber with a distinguished term at the shift. -/
def SignedConeStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] {E : Type} [NontriviallyNormedField E] [CharZero E]
    [CompleteSpace E] [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T] [ContinuousSMul H T] (ν : Measure H) [ν.IsHaarMeasure]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    let N := {v : T | IsNilpotent (i v)}
    (Set.range (fun v : N => orbit H v.val)).Finite →
    (∀ v ∈ N, ∃ R, QuotientOrbital ν v R) →
    ∃ (b : ℕ) (χ : T → Fin b → F) (O : Type) (_ : Fintype O)
      (Γ : CharacterGerm.{0,0,0,0} Unit T O) (r₀ : O),
      χ ⁻¹' {χ 0} = N ∧ SignedGermData ν i z Γ r₀ ∧ Γ.InvariantFiber (G := H) χ

end Langlands.Endoscopy.Generic
