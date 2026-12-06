import Mathlib.MeasureTheory.Group.Measure
import Langlands.Shimura.Satake.IwasawaOrbitalConjugacyStatement

/-!
# Satake support and orbital support counts
-/

open MeasureTheory
open scoped ENNReal

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] {K B : Subgroup G}
  {Λ : Type*} [AddCommGroup Λ] {Ω : Type*} [CommRing Ω]

/-- The valuation slice of the support of a level Hecke function. -/
def IwasawaValuation.satakeSupport (ν : IwasawaValuation K B Λ)
    (a : LevelHeckeAlgebra Ω K) (l : Λ) : Set (G ⧸ K) :=
  {q | ν.coset q = l ∧ heckeFun a q ≠ 0}

variable [TopologicalSpace G]

/-- A scaling formula for the Lang homeomorphism relates the size of the discrete
orbital support to the size of the valuation slice of the Hecke support. -/
def IwasawaOrbitalCountStatement [IsTopologicalGroup G]
    (ν : IwasawaValuation K B Λ) (Ω : Type*) [CommRing Ω]
    (U : Subgroup G) [MeasurableSpace U] [BorelSpace U] (μ : Measure U) : Prop :=
  (∀ q : G ⧸ K, ν.coset q = 0 ↔ ∃ u : U, ((u : G) : G ⧸ K) = q) →
    IsOpen (K.subgroupOf U : Set U) → IsCompact (K.subgroupOf U : Set U) →
    μ.IsHaarMeasure →
    ∀ (t : G), t ∈ B → ∀ (e : U ≃ₜ U),
      (∀ u : U, t * (e u : G) = (u : G)⁻¹ * t * (u : G)) →
      ∀ (c : ℝ≥0∞), Measure.map e μ = c • μ →
        ∀ a : LevelHeckeAlgebra Ω K,
          (ν.orbitalSupport a t).Finite ∧
            ((ν.orbitalSupport a t).ncard : ℝ≥0∞) =
              c * ((ν.satakeSupport a (ν t)).ncard : ℝ≥0∞)

end Langlands.Shimura.SatakeAlgebra
