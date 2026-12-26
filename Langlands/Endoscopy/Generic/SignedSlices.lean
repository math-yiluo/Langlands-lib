import Langlands.Endoscopy.Generic.SignedGermOrbits
import Langlands.Endoscopy.Generic.PrincipalSlices

/-! # Signed regular slices from a patch about the shift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory MulAction Filter
open scoped NNReal _root_.Topology
universe h o k

/-- Compact open patches about the shift isolate its regular orbital distribution.
For an ambient-conjugacy-stable row, one incident term then gives all regular
slices up to positive normalization fixing the initial distribution. -/
def SignedSlicesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] {E : Type} [NontriviallyNormedField E] [CharZero E]
    [CompleteSpace E] [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    ∀ {O : Type o} [Fintype O] (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData ν i z Γ r₀ →
      (∀ v, i v ^ (n+1) = 0 → i v ^ n ≠ 0 → ∃ r, v ∈ (Γ.regular r).support) →
      ∃ W : Set T, z ∈ W ∧ IsClopen W ∧ IsCompact W ∧
        ∀ (U : Set T) (ho : IsClopen U) (hk : IsCompact U), z ∈ U → U ⊆ W →
          let φ := Hecke.TestFunction.characteristic ho hk
          Γ.regular r₀ φ ≠ 0 ∧ (∀ p, p ≠ r₀ → Γ.regular p φ = 0) ∧
          (∀ b, Γ.lower b φ = 0) ∧
          ∀ (A : OrbitRow ν T) (s : Fˣ) (δ : ℂ) (j : Fin A.count),
            (∀ l, (A.term l).weight ≠ 0) →
            (∀ p q, (A.term p).x ∈ orbit H (A.term q).x → p = q) →
            (∀ p v, (∃ Q : GeneralLinear (n+1) E, i v * Q.val = Q.val * i (A.term p).x) →
              ∃ q, v ∈ orbit H (A.term q).x) →
            ‖δ‖ = 1 →
            (∀ᶠ m in atTop,
              (A.term j).weight * (dilationRadius s ^ Γ.dim) ^ m * (A.term j).slice s m U =
                δ * Γ.regular r₀ φ ∧
              ∀ l, l ≠ j → ∀ g : H, (s ^ 2) ^ m • (g⁻¹ • (A.term l).x) ∉ U) →
            ∃ (a : O → ℝ≥0) (Δ : O → ℂ), a r₀ = 1 ∧ Δ r₀ = δ ∧ (∀ r, a r ≠ 0) ∧
              (∀ r, ‖Δ r‖ = 1) ∧
              A.RegularSlices { Γ with regular := fun r => (a r : ℂ) • Γ.regular r } s Δ

end Langlands.Endoscopy.Generic
