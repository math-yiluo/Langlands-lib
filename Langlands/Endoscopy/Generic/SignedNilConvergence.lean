import Langlands.Endoscopy.Generic.SignedOrbitModulus

/-! # Existence of nilpotent quotient orbital distributions for a signed involution -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis
universe h

/-- Every nilpotent in the full signed skew space has a quotient orbital
formula for the prescribed Haar measure of the fixed group. -/
def SignedNilConvergenceStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {E : Type} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsUltrametricDist E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (ι : H →* GeneralLinear n E) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E),
    Topology.IsEmbedding ι → (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    ∀ (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (v : T),
      IsNilpotent (i v) → ∃ D : Distribution T, QuotientOrbital ν v D

end Langlands.Endoscopy.Generic
