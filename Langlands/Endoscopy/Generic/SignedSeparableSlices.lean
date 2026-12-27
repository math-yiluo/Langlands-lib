import Mathlib.FieldTheory.Separable
import Langlands.Endoscopy.Generic.SignedGermOrbits
import Langlands.Endoscopy.Tempered.TracePowerSlicesStatement
import Langlands.Endoscopy.Tempered.WhittakerRayStatement

/-! # Signed slices over a separable characteristic polynomial -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory MulAction NormedSpace Filter
open scoped _root_.Topology
universe h o k

set_option maxHeartbeats 800000 in
/-- The signed frame works at every matrix of separable characteristic
polynomial. On this locus a separated row covering the skew part of an
ambient conjugacy class gives regular slices at the incident mass ratios. -/
def SignedSeparableSlicesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction H T] (ν : Measure H) [ν.IsHaarMeasure]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear (n+1) E)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T)
    (e : OpenPartialHomeomorph T H),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Topology.IsEmbedding i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    0 ∈ e.source → e 0 = 1 → (∀ y ∈ e.source, (ι (e y)).val = exp (i y)) →
    ∀ {O : Type o} (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData ν i z Γ r₀ →
      ∃ (m : ℕ) (u : Fin m → E) (k : Fin m → ℕ) (C : T → (Fin m → F) →L[F] T)
        (N : O → OrbitTerm ν T),
        let x := fun r => (N r).x
        let χ := fun y j => Algebra.trace F E (Matrix.trace (u j • i y ^ (k j + 1)))
        let framed := fun y => Function.Injective (C y) ∧
          ∀ w, Commute (i w) (i y) ↔ w ∈ (C y).range
        Γ.dim = ∑ j, 2 * k j ∧ (∀ j, k j ≤ n ∧ u j ≠ 0) ∧ Continuous C ∧
        (∀ y b, i (C y b) = ∑ j, b j • (u j • i y ^ k j)) ∧
        x r₀ = z ∧ (∀ r, Γ.regular r = (N r).integral) ∧
        (∀ r p, x r ∈ orbit H (x p) → r = p) ∧
        (∀ r, ∀ᶠ y in 𝓝 (x r), framed y) ∧
        (∀ r, ∀ t : Fˣ, ∃ g : H, (t ^ 2) • (g • x r) = x r) ∧
        (∀ y y', χ y = χ y' ↔ (i y).charpoly = (i y').charpoly) ∧
        (∀ y, (i y).charpoly.Separable → framed y) ∧
        ∀ [MeasurableSpace (Fin m → F)] [BorelSpace (Fin m → F)]
          (db : Measure (Fin m → F)) [db.IsAddHaarMeasure],
          ∃ c : O → ℝ, (∀ r, 0 < c r ∧ (N r).FrameMass e (C (x r)) db (c r : ℂ)) ∧
          ∀ (A : OrbitRow ν T) (v : T),
            let X := fun j => (A.term j).x
            (i v).charpoly.Separable → (∀ j l, X j ∈ orbit H (X l) → j = l) →
            (∀ y, (∃ P : GeneralLinear (n+1) E, i y = P.val * i v * (P⁻¹).val) ↔
              ∃ j, y ∈ orbit H (X j)) →
            ∃ a : Fin A.count → ℝ,
              (∀ j, 0 < a j ∧ (A.term j).FrameMass e (C (X j)) db (a j : ℂ)) ∧
              ∀ (s : Fˣ) (w : Fin A.count → ℂ) (Δ : O → ℂ), ‖(s : F)‖ < 1 →
                (∀ r j, x r ∈ closure (Set.range (fun p : ℕ × H =>
                  (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) → w j = Δ r * ((a j : ℂ) / (c r : ℂ))) →
                Continuous χ ∧ (∀ (g : H) y, χ (g • y) = χ y) ∧
                  (A.withWeights w).RegularSlices Γ s Δ

end Langlands.Endoscopy.Generic
