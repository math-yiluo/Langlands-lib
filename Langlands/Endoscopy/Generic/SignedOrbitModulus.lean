import Langlands.Endoscopy.Generic.SignedTrace
import Langlands.Endoscopy.Generic.OrbitScaling

/-! # Quotient orbital distributions for the fixed group of the signed twist -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution Tempered MulAction
universe h

/-- Rank of the commutator on the embedded Lie algebra, with values in matrices. -/
def signedOrbitDimension {F E T : Type} [Field F] [Field E] [Algebra F E]
    [AddCommGroup T] [Module F T] {n : ℕ} (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (x : T) : ℕ :=
  Module.finrank F (LinearMap.range
    ((LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i))

/-- Stabilizers in the fixed group are unimodular. For nilpotents, the
quotient orbital distributions have orbit closure as support and transform
by the rank of the commutator under square dilation. -/
def SignedOrbitModulusStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type} [NontriviallyNormedField E] [CompleteSpace E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (ι : H →* GeneralLinear n E) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E),
    Topology.IsEmbedding ι → (∀ g, glTwist σ n hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    ContinuousSMul H T ∧ ∀ x : T,
      let S := stabilizer H x
      let m := signedOrbitDimension i x
      (∀ d : Module.End F T, (∀ v, i (d v) = i x * i v - i v * i x) →
        Module.finrank F (LinearMap.range d) = m) ∧
      (∀ [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
        (ds : Measure S) [ds.IsHaarMeasure], ds.IsMulRightInvariant) ∧
      (IsNilpotent (i x) → OrbitModulus F H x m ∧
        ∀ (μ : Measure H) [μ.IsHaarMeasure] (D : Distribution T), QuotientOrbital μ x D →
          D.support = closure (orbit H x) ∧ SquareHomogeneous F D m)

end Langlands.Endoscopy.Generic
