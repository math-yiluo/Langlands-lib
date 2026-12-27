import Langlands.Endoscopy.Generic.SignedSeparableSlices
import Langlands.Endoscopy.Tempered.SelfDualFrameStatement

/-! # Self-dual signed rows and the distinguished regular coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered Weighted MeasureTheory MulAction NormedSpace HarmonicAnalysis
  HarmonicAnalysis.UnitConjugation
open scoped NNReal
universe h o k

set_option maxHeartbeats 1600000 in
/-- At a separable signed fiber choose self-dual row measures. For any such
row the square-root discriminant gives regular slices with a positive
rescaling independent of the weights and fixing the distinguished label. -/
def SignedDiscriminantSlicesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] [ContinuousSMul H T]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T)
    (e : OpenPartialHomeomorph T H) (ψ : UnitaryAdditiveCharacter F)
    (β : LinearMap.BilinForm F T) (d₀ : T →ₗ[F] T) (L : AddSubgroup T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    β.Nondegenerate → (∀ y w, β y w = signedTraceForm F E (n+1) (i y) (i w)) →
    (∀ y, i (d₀ y) = i z * i y - i y * i z) → IsOpen (L : Set T) → IsCompact (L : Set T) →
    (∀ y, (∀ v ∈ L, ψ.complex (β v (d₀ y)) = 1) ↔
      y ∈ L ⊔ (LinearMap.ker d₀).toAddSubgroup) →
    ∀ {O : Type o} (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData ν i z Γ r₀ →
      (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace F D] [FiniteDimensional F D]
        [MeasurableSpace D] [BorelSpace D] (db : Measure D) [db.IsAddHaarMeasure]
        (C : D →L[F] T) (M : OrbitTerm ν T) (q : ℂ),
        M.x = z → Γ.regular r₀ = M.integral → Function.Injective C →
        (∀ y, Commute (i y) (i z) ↔ y ∈ C.range) → M.FrameMass e C db q →
        q = ((pairingSelfDualMeasure ψ β).real (L : Set T) : ℂ) /
          (db.real (C ⁻¹' (L : Set T)) : ℂ)) →
      ∃ (d : T → T →ₗ[F] T) (N : O → OrbitTerm ν T),
        (∀ y w, i (d y w) = i y * i w - i w * i y) ∧ d z = d₀ ∧
        (N r₀).x = z ∧ (∀ r, Γ.regular r = (N r).integral) ∧
        ∀ v : T, (i v).charpoly.Separable →
          let covers := fun A : OrbitRow ν T =>
            (∀ j l, (A.term j).x ∈ orbit H (A.term l).x → j = l) ∧
            (∀ y, (∃ P : GeneralLinear (n+1) E, i y = P.val * i v * (P⁻¹).val) ↔
              ∃ j, y ∈ orbit H (A.term j).x) ∧
            (∀ j, (A.term j).SelfDualMass ψ β e (d (A.term j).x) 1)
          (∃ A, covers A ∧ 0 < A.count ∧
            ∀ j, (A.term j).weight = 1 ∧ IsClosed (orbit H (A.term j).x)) ∧
          ∀ A, covers A →
            let δ := fun j => Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
              (detModuloKernel (d (A.term j).x)))
            (∀ j, 0 < δ j) ∧ ∃ (J : O → Fin A.count) (b : O → ℝ≥0),
              (∀ r, b r ≠ 0) ∧ b r₀ = 1 ∧
              (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ r j, (N r).x ∈ closure (Set.range
                (fun p : ℕ × H => (s ^ 2) ^ p.1 • (p.2⁻¹ • (A.term j).x))) ↔ j = J r) ∧
              ∀ (w : Fin A.count → ℂ) (s : Fˣ), ‖(s : F)‖ < 1 →
                (A.withWeights (fun j => w j * (δ j : ℂ))).RegularSlices
                  { Γ with regular := fun r => (b r : ℂ) • Γ.regular r } s (w ∘ J)

end Langlands.Endoscopy.Generic
