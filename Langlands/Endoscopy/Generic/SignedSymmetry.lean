import Langlands.Endoscopy.Generic.SignedGermOrbits

/-! # Haar-preserving symmetries of signed regular orbits -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MulAction
universe h o

/-- Move the shift to a given full string by simultaneous automorphisms
of the group and Lie algebra. On separated families of orbits stable under
ambient conjugacy these automorphisms induce involutions. -/
def SignedSymmetryStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [IsTopologicalRing E]
    {T : Type} [AddCommGroup T] [Module F T] [TopologicalSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H T] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ M, M ∈ Set.range i ↔ signedAdjoint σ (n+1) M = -M) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    ∀ x : T, i x ^ (n+1) = 0 → i x ^ n ≠ 0 →
    ∃ (α : H ≃ₜ* H) (A : T ≃L[F] T) (P : GeneralLinear (n+1) E) (u : H),
      A z = x ∧ μ.map α = μ ∧ (∀ j v, A (j • v) = α j • A v) ∧
      (∀ j, ι (α j) = P * ι j * P⁻¹) ∧ (∀ v, i (A v) = P.val * i v * (P⁻¹).val) ∧
      (∀ j, α (α j) = u * j * u⁻¹) ∧ (∀ v, A (A v) = u • v) ∧
      ∀ {O : Type o} (y : O → T), (∀ p q, y p ∈ orbit H (y q) → p = q) →
        (∀ p v, (∃ Q : GeneralLinear (n+1) E, i v * Q.val = Q.val * i (y p)) →
          ∃ q, v ∈ orbit H (y q)) →
        ∃ τ : Equiv.Perm O, Function.Involutive τ ∧ ∀ p, A (y p) ∈ orbit H (y (τ p))

end Langlands.Endoscopy.Generic
