import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! # Localizing a bound for the integral on an image -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HereditarilyLindelofSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y)

/-- Local bounds on the weighted integral over images imply the same bound
on the full measurable source, even if the image is covered more than once. -/
def LocalizedImageIntegralStatement
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ (T : X → Y) (s : Set X) (g : Y → ℝ≥0∞) (w : X → ℝ≥0∞), MeasurableSet s →
    (∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ a ⊆ s ∩ U, MeasurableSet a →
        (∫⁻ y in T '' a, g y ∂ν) ≤ ∫⁻ z in a, w z ∂μ) →
    (∫⁻ y in T '' s, g y ∂ν) ≤ ∫⁻ z in s, w z ∂μ

theorem localizedImageIntegral : LocalizedImageIntegralStatement μ ν := by
  intro T s g w hs hloc
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  classical
  let : Nonempty s := hne.to_subtype
  choose U hU hmem hbound using fun x : s => hloc x x.property
  have hcov : s ⊆ ⋃ x : s, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨b, hb⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U hU hcov
  let A (i : ℕ) := s ∩ U (b i)
  let P := disjointed A
  have hp : (⋃ i, P i) = s := by
    rw [iUnion_disjointed, show (⋃ i, A i) = s ∩ ⋃ i, U (b i) by simp [A, inter_iUnion]]
    exact inter_eq_left.mpr hb
  have hP (i : ℕ) : MeasurableSet (P i) :=
    MeasurableSet.disjointed (fun j => hs.inter (hU (b j)).measurableSet) i
  calc
    (∫⁻ y in T '' s, g y ∂ν) = ∫⁻ y in ⋃ i : ℕ, T '' P i, g y ∂ν := by
      rw [← image_iUnion, hp]
    _ ≤ ∑' i : ℕ, ∫⁻ y in T '' P i, g y ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' i : ℕ, ∫⁻ z in P i, w z ∂μ :=
      ENNReal.tsum_le_tsum fun i => hbound (b i) (P i) (disjointed_le A i) (hP i)
    _ = ∫⁻ z in s, w z ∂μ := by rw [← lintegral_iUnion hP (disjoint_disjointed A), hp]

end Langlands.Analysis
