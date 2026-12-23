import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-! # The integral subgroup of the restricted product in global descent -/

open MeasureTheory RestrictedProduct Set
open scoped ENNReal

namespace Langlands.Stabilization.Descent

universe u v

/-- The subgroup integral everywhere and equal to the identity on `W`. -/
def Tamagawa.integralSubgroup {ι : Type v} {J : ι → Type u} [∀ i, CommGroup (J i)]
    (K : ∀ i, Subgroup (J i)) (W : Finset ι) : Subgroup (Πʳ i, [J i, K i]) where
  carrier := {x | (∀ i, x i ∈ K i) ∧ (∀ i ∈ W, x i = 1)}
  one_mem' := ⟨fun i => (K i).one_mem, fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := ⟨fun i => (K i).mul_mem (hx.1 i) (hy.1 i), fun i hi => by
    change x i * y i = 1
    rw [hx.2 i hi, hy.2 i hi, one_mul]⟩
  inv_mem' {x} hx := ⟨fun i => (K i).inv_mem (hx.1 i), fun i hi => by
    change (x i)⁻¹ = 1
    rw [hx.2 i hi, inv_one]⟩

open Tamagawa

/-- A single base cylinder normalization gives all the integral volumes,
including after enlargement of the exceptional set. -/
def TamagawaProductStatement : Prop :=
  ∀ (ι : Type v) (J C : ι → Type u) [∀ i, CommGroup (J i)] [∀ i, Finite (J i)]
    [∀ i, TopologicalSpace (J i)] [∀ i, DiscreteTopology (J i)]
    [∀ i, MeasurableSpace (J i)] [∀ i, BorelSpace (J i)]
    [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
    (K : ∀ i, Subgroup (J i)) (ν : ∀ i, Measure (J i)) [∀ i, (ν i).IsHaarMeasure]
    [MeasurableSpace (Πʳ i, [J i, K i])] [BorelSpace (Πʳ i, [J i, K i])]
    (μ : Measure (Πʳ i, [J i, K i])) [μ.IsHaarMeasure] (V : Finset ι),
    (∀ i, ν i {1} = (Nat.card (C i) : ℝ≥0∞)⁻¹) →
    (∀ i ∉ V, ν i (K i) = 1) →
    μ {x | ∀ i, x i ∈ K i} = ∏ i ∈ V, ν i (K i) →
    ∀ W : Finset ι, V ⊆ W →
      μ {x | ∀ i, x i ∈ K i} = (∏ i ∈ W, ν i (K i)) ∧
      IsCompact (integralSubgroup K W : Set (Πʳ i, [J i, K i])) ∧
      IsOpen (integralSubgroup K W : Set (Πʳ i, [J i, K i])) ∧
      μ (integralSubgroup K W) = (∏ i ∈ W, (Nat.card (C i) : ℝ≥0∞)⁻¹) ∧
      μ.real (integralSubgroup K W) * (∏ i : W, (Nat.card (C i) : ℝ)) = 1

end Langlands.Stabilization.Descent
