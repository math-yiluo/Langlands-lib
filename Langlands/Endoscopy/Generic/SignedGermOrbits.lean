import Langlands.Endoscopy.Generic.SignedOrbitModulus
import Langlands.Endoscopy.Generic.SignedOrbitSection
import Langlands.Endoscopy.Tempered.OrbitalSeparationStatement

/-! # Nilpotent orbital data for a twisted character germ -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered MulAction
universe h o k

/-- A germ whose measures are quotient orbital distributions of the stated
commutator ranks, with distinct regular orbits through the chosen representatives. -/
def SignedGermData {F E : Type} [Field F] [Field E] [Algebra F E]
    {T : Type} [AddCommGroup T] [Module F T] [TopologicalSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T]
    (ν : Measure H) {n : ℕ} (i : T →ₗ[F] Matrix (Fin n) (Fin n) E) (z : T)
    {O : Type o} (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O) : Prop :=
  ∃ (x : O → T) (y : Γ.K → T), x r₀ = z ∧ (∀ a b, x a ∈ orbit H (x b) → a = b) ∧
    (∀ a, IsNilpotent (i (x a)) ∧ signedOrbitDimension i (x a) = Γ.dim ∧
      QuotientOrbital ν (x a) (Γ.regular a)) ∧
    (∀ j, IsNilpotent (i (y j)) ∧ signedOrbitDimension i (y j) = Γ.lowerDim j ∧
      QuotientOrbital ν (y j) (Γ.lower j))

/-- The geometric germ conditions for the signed compact tests and principal
comparison follow from quotient orbital formulas for nilpotent representatives. -/
def SignedGermOrbitsStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] {E : Type} [NontriviallyNormedField E] [CharZero E]
    [CompleteSpace E] [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T] (ν : Measure H) [ν.IsHaarMeasure]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    ∀ {O : Type o} [Fintype O] (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData ν i z Γ r₀ →
      (∀ a, SquareHomogeneous F (Γ.regular a) Γ.dim) ∧
      (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) ∧
      (∀ a, a ≠ r₀ → z ∉ (Γ.regular a).support) ∧ (∀ j, z ∉ (Γ.lower j).support) ∧
      signedOrbitDimension i z = Γ.dim ∧ QuotientOrbital ν z (Γ.regular r₀) ∧
      ∀ (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F T}
        (hs : β.IsSymm) (hn : β.Nondegenerate) (dT : AdditiveHaarMeasure T),
        LinearIndependent ℂ (fun a => (Γ.regular a).comp (pairingFourierSB ψ hs hn dT))

end Langlands.Endoscopy.Generic
