import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Weighted lattice counts in products of number fields -/

noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding Module Metric Filter
open scoped nonZeroDivisors Pointwise Topology Classical

namespace Langlands.Global.IdealCount

universe u v w

/-- The reciprocal absolute norm of a nonzero fractional ideal. -/
def mass {K : Type u} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm I.val : ℝ)⁻¹

/-- Normalized count of points of an ideal in a real dilation of a ball about one
in the mixed embedding, using the supremum of the archimedean absolute values. -/
def count {K : Type u} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (r x : ℝ) : ℝ :=
  (Nat.card (x • closedBall (1 : mixedSpace K) r ∩ idealLattice K I : Set (mixedSpace K)) : ℝ) /
    x ^ finrank ℚ K

/-- Archimedean volume divided by the covolume of the ring of integers. -/
def density (K : Type u) [Field K] [NumberField K] (r : ℝ) : ℝ :=
  volume.real (closedBall (1 : mixedSpace K) r) /
    ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|)

/-- Signed weighted ideal counts in independently expanding windows converge to
an archimedean density times the sum of the finite masses. -/
def WeightedIdealCountStatement : Prop :=
  ∀ {ι : Type v} [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (r : ι → ℝ), (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) →
    ∀ (x : ℕ → ι → ℝ), (∀ i, Tendsto (fun n => x n i) atTop atTop) →
    ∀ {α : Type w} (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ),
    Summable (fun a => c a * ∏ i, mass (I a i)) →
    Tendsto (fun n => ∑' a, c a * ∏ i, count (I a i) (r i) (x n i)) atTop
      (𝓝 ((∏ i, density (K i) (r i)) * ∑' a, c a * ∏ i, mass (I a i)))

end Langlands.Global.IdealCount
