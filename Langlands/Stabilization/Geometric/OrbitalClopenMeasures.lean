import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Independence of orbital integrals by clopen cuts on a quotient -/

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Classical
set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Geometric

variable {P : Type u} {X : Type v} [MeasurableSpace X] {ι : Type w}
    {T : Submodule ℂ (P → ℂ)}

/-- An orbital functional evaluated by integration over a parametrizing
space. Only the map into the quotient must be measurable. -/
structure OrbitalEvaluation (π : P → X) (s : Set X) (L : T →ₗ[ℂ] ℂ) where
  Domain : Type u
  [measurableSpace : MeasurableSpace Domain]
  μ : Measure Domain
  point : Domain → P
  measurable : Measurable (π ∘ point)
  supported : ∀ y, π (point y) ∈ s
  scale : ℂ
  integrable : ∀ f : T, Integrable (f.val ∘ point) μ
  eval : ∀ f : T, L f = scale * ∫ y, f.val (point y) ∂μ

namespace OrbitalEvaluation

attribute [local instance] measurableSpace

variable {π : P → X} {s : Set X} {L : T →ₗ[ℂ] ℂ} (D : OrbitalEvaluation π s L)

/-- Weight the orbital measure by a fixed test before pushing it to the
quotient. The orbital measure itself need not have finite total mass. -/
def weighted (f : T) : VectorMeasure X ℂ :=
  D.scale • (D.μ.withDensityᵥ (f.val ∘ D.point)).map (π ∘ D.point)

theorem weighted_apply (f : T) {U : Set X} (hU : MeasurableSet U) :
    D.weighted f U = D.scale * ∫ y, (π ⁻¹' U).indicator f.val (D.point y) ∂D.μ := by
  rw [weighted, smul_apply, smul_eq_mul, VectorMeasure.map_apply _ D.measurable hU,
    withDensityᵥ_apply (D.integrable f) (D.measurable hU), ← integral_indicator (D.measurable hU)]
  congr 1

theorem own (f : T) (hs : MeasurableSet s) : D.weighted f s = L f := by
  rw [D.weighted_apply f hs, D.eval]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    indicator_of_mem (show D.point y ∈ π ⁻¹' s from D.supported y) _)

theorem other (f : T) {U : Set X} (hU : MeasurableSet U) (h : Disjoint s U) :
    D.weighted f U = 0 := by
  have he (y) : (π ⁻¹' U).indicator f.val (D.point y) = 0 :=
    indicator_of_notMem (show D.point y ∉ π ⁻¹' U from
      fun hy => disjoint_left.mp h (D.supported y) hy) _
  rw [D.weighted_apply f hU]
  simp only [he, integral_zero, mul_zero]

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    [ZeroDimensionalSpace X]

private theorem ext_clopen {μ : VectorMeasure X ℂ} (h : ∀ U : Set X, IsClopen U → μ U = 0) :
    μ = 0 := by
  refine VectorMeasure.ext_of_generateFrom {U : Set X | IsClopen U}
    (fun U hU => h U hU) ?_ ?_ (h univ isClopen_univ)
  · exact BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  · intro U hU V hV _
    exact IsClopen.inter hU hV

/-- Cut one test at a time. Vanishing on all clopen cuts gives vanishing
of the weighted measure, hence also vanishing on each Borel class. -/
theorem independent {E : ι → Set X} {Λ : ι → T →ₗ[ℂ] ℂ}
    (D : ∀ i, OrbitalEvaluation π (E i) (Λ i))
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hn : ∀ i, Λ i ≠ 0)
    (hc : ∀ U : Set X, IsClopen U → ∀ f : T, (π ⁻¹' U).indicator f.val ∈ T) :
    LinearIndependent ℂ Λ := by
  rw [linearIndependent_iff']
  intro t a ha i hi
  obtain ⟨f,hf⟩ : ∃ f : T, Λ i f ≠ 0 := by
    by_contra! h
    exact hn i (LinearMap.ext h)
  let μ := ∑ j ∈ t, a j • (D j).weighted f
  have apply_sum (U : Set X) : μ U = ∑ j ∈ t, a j * (D j).weighted f U := by
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have hz : μ = 0 := by
    refine ext_clopen fun U hU => ?_
    let g : T := ⟨_,hc U hU f⟩
    have he := DFunLike.congr_fun ha g
    rw [apply_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at he
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
    rw [(D j).weighted_apply f hU.isOpen.measurableSet, (D j).eval]
  have h := apply_sum (E i)
  rw [hz, zero_apply, Finset.sum_eq_single_of_mem i hi, (D i).own f (hm i)] at h
  · exact (mul_eq_zero.mp h.symm).resolve_right hf
  · intro j _ hji
    rw [(D j).other f (hm i) (hd hji), mul_zero]

end OrbitalEvaluation
end Langlands.Stabilization.Geometric
