import Langlands.GroupScheme.Torus.BoundedSequences
import Mathlib.RingTheory.LaurentSeries

/-! # Bounded Laurent sequences after finite extension -/

universe u

namespace Langlands.GroupScheme.CharacterAction

/-- A finite extension of the Laurent field has a discrete valuation ring of
integral elements. A bounded sequence has a common denominator in the base
power series ring, and boundedness is invariant under field automorphisms
and detected after scalar extension. -/
def BoundedExtensionStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra (LaurentSeries K) L]
    [Algebra (PowerSeries K) L] [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [Module.Finite (LaurentSeries K) L],
    ∃ O : ValuationSubring L, IsDiscreteValuationRing O ∧
      (∀ z : L, z ∈ O ↔ IsIntegral (PowerSeries K) z) ∧
      (∀ x : ℕ → L, x ∈ boundedSequences O ↔
        ∃ r : PowerSeries K, r ≠ 0 ∧ ∀ i, IsIntegral (PowerSeries K) (algebraMap _ L r * x i)) ∧
      (∀ (σ : L ≃ₐ[LaurentSeries K] L) (x : ℕ → L),
        (fun i => σ (x i)) ∈ boundedSequences O ↔ x ∈ boundedSequences O) ∧
      ∀ x : ℕ → LaurentSeries K,
        (fun i => algebraMap (LaurentSeries K) L (x i)) ∈ boundedSequences O ↔
          x ∈ boundedSequences (Valued.v (R := LaurentSeries K)).valuationSubring

end Langlands.GroupScheme.CharacterAction
