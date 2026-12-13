import Langlands.Representation.CompactWeightFiniteIdentity
import Mathlib.MeasureTheory.Integral.Pi

/-! # Product weights on a finite product of compact spaces

On a finite product of compact Hausdorff probability spaces whose measures charge every
open set, products `x ↦ ∏ j, u j (x j)` of weights drawn from uniformly dense sets of
weights on the factors have normalized weights concentrated near any point in the uniform
closure of their span. Consequently a single element of that span reproduces any
finite-dimensional action-stable space of functions, as in
`Langlands.CompactWeightFiniteIdentity.compactWeightFiniteIdentity`. -/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.CompactProductWeights

universe uι uX uY

variable {ι : Type uι} [Fintype ι] {X : ι → Type uX} [∀ j, TopologicalSpace (X j)]

/-- The product weight `x ↦ ∏ j, u j (x j)` on the product space. -/
def productWeight (u : ∀ j, C(X j, ℂ)) : C(∀ j, X j, ℂ) :=
  ⟨fun x => ∏ j, u j (x j),
    continuous_finsetProd _ fun j _ => (u j).continuous.comp (continuous_apply j)⟩

@[simp]
theorem productWeight_apply (u : ∀ j, C(X j, ℂ)) (x : ∀ j, X j) :
    productWeight u x = ∏ j, u j (x j) := rfl

/-- The complex span of the product weights whose factors lie in the given sets. -/
def productWeightSpan (D : ∀ j, Set C(X j, ℂ)) : Submodule ℂ C(∀ j, X j, ℂ) :=
  Submodule.span ℂ {f | ∃ u : ∀ j, C(X j, ℂ), (∀ j, u j ∈ D j) ∧ productWeight u = f}

theorem productWeight_mem_productWeightSpan {D : ∀ j, Set C(X j, ℂ)} {u : ∀ j, C(X j, ℂ)}
    (hu : ∀ j, u j ∈ D j) : productWeight u ∈ productWeightSpan D :=
  Submodule.subset_span ⟨u, hu, rfl⟩

theorem productWeight_eq_prod (u : ∀ j, C(X j, ℂ)) :
    productWeight u = ∏ j, (u j).comp ⟨fun x : ∀ j, X j => x j, continuous_apply j⟩ := by
  ext x
  simp [ContinuousMap.coe_prod, Finset.prod_apply]

variable [∀ j, CompactSpace (X j)]

/-- Forming product weights is continuous for the uniform topologies. -/
theorem continuous_productWeight :
    Continuous (productWeight : (∀ j, C(X j, ℂ)) → C(∀ j, X j, ℂ)) := by
  simp_rw [funext productWeight_eq_prod]
  exact continuous_finsetProd _ fun j _ =>
    (ContinuousMap.continuous_precomp _).comp (continuous_apply j)

variable [∀ j, T2Space (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]

/-- **Normalized product bumps.** Let `μ j` be probability measures charging every open set
of compact Hausdorff spaces `X j`, and let `D j` be uniformly dense sets of continuous weights.
Every neighbourhood of a point of the product carries a weight in the uniform closure of the
span of products of weights from the `D j` that vanishes outside the neighbourhood and has
integral and integral of its norm equal to one for the product measure. -/
theorem exists_productBump (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, (μ j).IsOpenPosMeasure] (D : ∀ j, Set C(X j, ℂ)) (hD : ∀ j, Dense (D j))
    (x₀ : ∀ j, X j) {U : Set (∀ j, X j)} (hU : U ∈ 𝓝 x₀) :
    ∃ a ∈ closure (productWeightSpan D : Set C(∀ j, X j, ℂ)), (∀ x, a x ≠ 0 → x ∈ U) ∧
      (∫ x, a x ∂Measure.pi μ) = 1 ∧ (∫ x, ‖a x‖ ∂Measure.pi μ) = 1 := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, htU⟩ := hU
  choose a ha using fun j =>
    Langlands.Archimedean.CompactSmoothAverage.exists_normalized_weight (μ j) (x₀ j) (ht j)
  refine ⟨productWeight a, ?_, ?_, ?_, ?_⟩
  · have hcl : a ∈ closure (Set.univ.pi D) := by
      rw [(dense_pi Set.univ fun j _ => hD j).closure_eq]
      trivial
    exact map_mem_closure continuous_productWeight hcl fun u hu =>
      productWeight_mem_productWeightSpan fun j => hu j (mem_univ j)
  · intro x hx
    apply htU
    intro j _
    apply (ha j).1
    intro h0
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  · simp only [productWeight_apply]
    rw [integral_fintype_prod_eq_prod (fun j y => a j y)]
    simp [(ha _).2.1]
  · simp only [productWeight_apply, norm_prod]
    rw [integral_fintype_prod_eq_prod (fun j y => ‖a j y‖)]
    simp [(ha _).2.2]

/-- **A product-span weight reproducing a finite-dimensional space.** Let `μ j` be probability
measures charging every open set of compact Hausdorff spaces `X j`, let
`D j` be uniformly dense sets of continuous weights and let `x₀` be a point of the product.
Let `act : Y → (∀ j, X j) → Y` satisfy `act y x₀ = y`, and let `𝒱` be a finite-dimensional
space of complex functions on `Y` containing `y ↦ s (act y x)` for all `s ∈ 𝒱` and all `x`,
such that each `x ↦ s (act y x)` is continuous. Then one element `b` of the span of products
of weights from the `D j` satisfies `∫ b(x) s(act y x) d(∏ μ j)(x) = s(y)` for all `s ∈ 𝒱`
and `y ∈ Y`. The theorem `productWeightFiniteIdentity` assumes in addition that each factor
is second countable. -/
def ProductWeightFiniteIdentityStatement (μ : ∀ j, Measure (X j)) (D : ∀ j, Set C(X j, ℂ))
    (x₀ : ∀ j, X j) {Y : Type uY} (act : Y → (∀ j, X j) → Y) (𝒱 : Submodule ℂ (Y → ℂ)) :
    Prop :=
  have := ‹∀ j, BorelSpace (X j)›;
  have := ‹∀ j, T2Space (X j)›;
  have := ‹∀ j, CompactSpace (X j)›;
  (∀ j, IsProbabilityMeasure (μ j)) → (∀ j, (μ j).IsOpenPosMeasure) → (∀ j, Dense (D j)) →
  (∀ y, act y x₀ = y) → FiniteDimensional ℂ 𝒱 →
  (∀ s ∈ 𝒱, ∀ x, (fun y => s (act y x)) ∈ 𝒱) →
  (∀ s ∈ 𝒱, ∀ y, Continuous fun x => s (act y x)) →
  ∃ b ∈ productWeightSpan D, ∀ s ∈ 𝒱, ∀ y, ∫ x, b x * s (act y x) ∂Measure.pi μ = s y

theorem productWeightFiniteIdentity [∀ j, SecondCountableTopology (X j)]
    (μ : ∀ j, Measure (X j)) (D : ∀ j, Set C(X j, ℂ)) (x₀ : ∀ j, X j) {Y : Type uY}
    (act : Y → (∀ j, X j) → Y) (𝒱 : Submodule ℂ (Y → ℂ)) :
    ProductWeightFiniteIdentityStatement μ D x₀ act 𝒱 := by
  intro hμ hpos hD hx₀ hfin hstable hcont
  have : IsProbabilityMeasure (Measure.pi μ) := inferInstance
  exact Langlands.CompactWeightFiniteIdentity.compactWeightFiniteIdentity (Measure.pi μ) x₀
    (productWeightSpan D) act 𝒱 this (fun U hU => exists_productBump μ D hD x₀ hU) hx₀ hfin
    hstable hcont

end Langlands.CompactProductWeights
