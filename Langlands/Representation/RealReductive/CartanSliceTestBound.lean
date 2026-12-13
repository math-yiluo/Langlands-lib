import Langlands.Representation.RealReductive.UniformCartanConjugation

/-! # Two-sided tests near a translated Cartan slice -/

noncomputable section

open Filter Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

/-- The union of the conjugacy classes through `g` times the exponential of `W`. -/
def cartanSliceSaturation (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (W : Set 𝔱) (g : G) : Set G :=
  {x | ∃ t ∈ W, ∃ k : G, x = k * (g * R.cartanSlice 𝔱 t) * k⁻¹}

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

/-- Relative separation from the root walls gives a uniform two-sided neighborhood
inside the conjugacy saturation of a translated Cartan slice. -/
theorem exists_nhds_mul_mem_cartanSliceSaturation (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {δ : ℝ} (hδ : 0 < δ) {W : Set 𝔱} (hW : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
      (∀ i : B.NegativeLetterIndex,
        δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖) →
      ∀ y ∈ U, ∀ z ∈ U, y * g * z ∈ R.cartanSliceSaturation 𝔱 W g := by
  obtain ⟨V, hV, h⟩ := R.exists_nhds_conj_cartanSlice B h𝔱 hδ hW
  obtain ⟨U, hU, hUV⟩ := exists_nhds_one_split hV
  refine ⟨U, hU, ?_⟩
  intro g hfix hsep y hy z hz
  obtain ⟨t, ht, k, hk⟩ := h g hfix hsep (z * y) (hUV z hz y hy)
  refine ⟨t, ht, y * k, ?_⟩
  calc
    y * g * z = y * (g * (z * y)) * y⁻¹ := by group
    _ = y * k * (g * R.cartanSlice 𝔱 t) * (y * k)⁻¹ := by rw [hk]; group

/-- A two-sided spherical test estimate also controls lower bounds on regular
translated Cartan slices uniformly over points separated from the root walls. -/
theorem exists_cartanSlice_testBound {φ : G → ℝ} {Θ : G → ℂ}
    (htest : ∀ U ∈ 𝓝 (1 : G), ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : G) (c : ℂ), ‖c‖ ≤ 1 → ∀ b : ℝ,
      (∀ y ∈ U, ∀ z ∈ U, b ≤ (c * Θ (y * x * z)).re) → b ≤ φ x * C)
    (hconj : ∀ g : G, R.IsRegular g → ∀ k : G, Θ (k * g * k⁻¹) = Θ g)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {δ : ℝ} (hδ : 0 < δ) {W : Set 𝔱} (hW : W ∈ 𝓝 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
      (∀ i : B.NegativeLetterIndex,
        δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖) →
      ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ b : ℝ,
        (∀ t ∈ W, R.IsRegular (g * R.cartanSlice 𝔱 t) ∧
          b ≤ (c * Θ (g * R.cartanSlice 𝔱 t)).re) → b ≤ φ g * C := by
  obtain ⟨U, hU, h⟩ := R.exists_nhds_mul_mem_cartanSliceSaturation B h𝔱 hδ hW
  obtain ⟨C, hC, hbound⟩ := htest U hU
  refine ⟨C, hC, ?_⟩
  intro g hfix hsep c hc b hb
  apply hbound g c hc b
  intro y hy z hz
  obtain ⟨t, ht, k, hk⟩ := h g hfix hsep y hy z hz
  rw [hk, hconj _ (hb t ht).1 k]
  exact (hb t ht).2

end Langlands.RealReductive.RealReductiveGroup
