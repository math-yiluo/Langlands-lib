import Langlands.Endoscopy.Generic.SignedSeparableSlices

/-! # Incidence and phase of a signed separable fiber -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory MulAction NormedSpace
open scoped NNReal
universe h o k

set_option maxHeartbeats 1200000 in
/-- A separated row covering a separable signed fiber has a single incident
index for each regular label, valid for all contractions. After positive
rescaling the nonzero incident weights contribute their phases. -/
def SignedPhaseSlicesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T)
    (e : OpenPartialHomeomorph T H),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    ∀ {O : Type o} (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData ν i z Γ r₀ →
      ∃ (m : ℕ) (C : T → (Fin m → F) →L[F] T) (N : O → OrbitTerm ν T),
        let x := fun r => (N r).x
        Continuous C ∧ x r₀ = z ∧ (∀ r, Γ.regular r = (N r).integral) ∧
        ∀ [MeasurableSpace (Fin m → F)] [BorelSpace (Fin m → F)]
          (db : Measure (Fin m → F)) [db.IsAddHaarMeasure],
          ∃ c : O → ℝ, (∀ r, 0 < c r ∧ (N r).FrameMass e (C (x r)) db (c r : ℂ)) ∧
          ∀ v : T, (i v).charpoly.Separable →
            let covers := fun A : OrbitRow ν T =>
              (∀ j l, (A.term j).x ∈ orbit H (A.term l).x → j = l) ∧
              (∀ y, (∃ P : GeneralLinear (n+1) E, i y = P.val * i v * (P⁻¹).val) ↔
                ∃ j, y ∈ orbit H (A.term j).x)
            (∃ A, covers A ∧ 0 < A.count ∧
              ∀ j, (A.term j).weight = 1 ∧ IsClosed (orbit H (A.term j).x)) ∧
            ∀ A, covers A →
              ∃ (a : Fin A.count → ℝ) (J : O → Fin A.count),
                (∀ j, 0 < a j ∧ (A.term j).FrameMass e (C (A.term j).x) db (a j : ℂ)) ∧
                (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ r j, x r ∈ closure (Set.range
                  (fun p : ℕ × H => (s ^ 2) ^ p.1 • (p.2⁻¹ • (A.term j).x))) ↔ j = J r) ∧
                (∀ (w : Fin A.count → ℂ) (s : Fˣ), ‖(s : F)‖ < 1 →
                  (A.withWeights w).RegularSlices Γ s
                    (fun r => w (J r) / (a (J r) : ℂ) * (c r : ℂ))) ∧
                ∀ w : Fin A.count → ℂ, (∀ r, w (J r) ≠ 0) →
                  let Δ := fun r => w (J r) / (‖w (J r)‖ : ℂ)
                  ∃ b : O → ℝ≥0,
                    (∀ r, b r ≠ 0 ∧ (b r : ℝ) = ‖w (J r)‖ * c r / a (J r) ∧ ‖Δ r‖ = 1) ∧
                    (b r₀ = 1 ↔ ‖w (J r₀)‖ * c r₀ = a (J r₀)) ∧
                    ∀ s : Fˣ, ‖(s : F)‖ < 1 → (A.withWeights w).RegularSlices
                      { Γ with regular := fun r => (b r : ℂ) • Γ.regular r } s Δ

end Langlands.Endoscopy.Generic
