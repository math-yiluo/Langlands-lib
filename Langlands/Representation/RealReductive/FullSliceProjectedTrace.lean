import Langlands.Representation.CompactRepresentativeMatrixType
import Langlands.Representation.Archimedean.CompactManifoldTestAverage
import Langlands.Representation.RealReductive.FullSliceEnvelopingIntegration
import Langlands.Representation.RealReductive.TensoringProjectedTrace

/-! # Projected traces on compactly averaged full-slice tests -/

noncomputable section

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
open scoped ContDiff Manifold Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
private local instance : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isCompact_maximalCompact

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "K" => R.maximalCompact
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

variable (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (ν : Measure R.maximalCompact)
  [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] {χ : R.splitComponent →* ℂˣ}

/-- Average the group test against a weight on the maximal compact subgroup
and transfer it to the full slice. -/
def leftAverageFullSliceTest (f : ManifoldTestFunction I G) :
    C(K, ℂ) →ₗ[ℂ] TestFunction R χ :=
  (R.fullSliceTestEquiv h₀ hs).toLinearMap ∘ₗ leftAverageManifoldTest I ν f

include h₀ hs in
/-- Integrating a test averaged by a finite left translation type has finite rank
and takes values in the Harish-Chandra space. -/
theorem integratedOperator_range_fullSlice_average
    (π : HilbertRepresentation.{v, w} G)
    (hπ : IsAdmissibleLC π.action K) (f : ManifoldTestFunction I G) {a : C(K, ℂ)}
    (ha : IsLeftFinite a) :
    let b : TestFunction R χ := R.leftAverageFullSliceTest h₀ hs ν f a
    FiniteDimensional ℂ (integratedOperator π μ b).toLinearMap.range ∧
      (integratedOperator π μ b).toLinearMap.range ≤ harishChandraSpace R π.toFrechet := by
  obtain ⟨d, σ, W, x, hσ, rfl, hW⟩ :=
    CompactRepresentativeWeights.exists_leftRegular_matrixType ha
  let F : (Fin d → ℂ) →ₗ[ℂ] TestFunction R χ :=
    R.leftAverageFullSliceTest h₀ hs ν f ∘ₗ W
  have hF (k : K) (y : Fin d → ℂ) (g : R.zeroGroup) :
      (F (σ k *ᵥ y)).val g = (F y).val ((k : G)⁻¹ * g) := by
    change (leftAverageManifoldTest I ν f (W (σ k *ᵥ y))).val g =
      (leftAverageManifoldTest I ν f (W y)).val ((k : G)⁻¹ * g)
    rw [hW, leftAverageManifoldTest_leftRegular]
    rfl
  exact integratedOperator_range_of_leftType π μ σ F hF hσ hπ x

local notation "HC(" π ")" => harishChandraSpace R (HilbertRepresentation.toFrechet π)
local notation "Pz(" τ ", " z ")" =>
  UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (HilbertRepresentation.toFrechet τ)) z

include h₀ hs in
/-- Differentiating a full-slice test averaged by a finite left translation type
has the trace on the embedded Harish-Chandra module whenever the differential
acts as a projection onto that module. -/
theorem operatorTrace_fullSlice_average_of_projector
    (π τ : HilbertRepresentation.{v, w} G)
    (hπ : IsAdmissibleLC π.action K) (hτ : IsAdmissibleLC τ.action K)
    (A : HC(π) →ₗ[ℂ] HC(τ)) (hA : Function.Injective A)
    (hAK : ∀ k x, A (harishChandraKAction R π.toFrechet k x) =
      harishChandraKAction R τ.toFrechet k (A x))
    (hAL : ∀ X x, A (harishChandraLieAction R π.toFrechet X x) =
      harishChandraLieAction R τ.toFrechet X (A x))
    (z : U) (hz : IsIdempotentElem (Pz(τ, z))) (hAz : A.range = (Pz(τ, z)).range)
    (hzK : ∀ k x, Pz(τ, z) (harishChandraKAction R τ.toFrechet k x) =
      harishChandraKAction R τ.toFrechet k (Pz(τ, z) x))
    (hzL : ∀ X x, Pz(τ, z) (harishChandraLieAction R τ.toFrechet X x) =
      harishChandraLieAction R τ.toFrechet X (Pz(τ, z) x))
    (f : ManifoldTestFunction I G) {a : C(K, ℂ)} (ha : IsLeftFinite a) :
    let b := leftAverageManifoldTest I ν f a
    let s : TestFunction R χ := R.leftAverageFullSliceTest h₀ hs ν f a
    let q : TestFunction R χ := R.fullSliceTestEquiv h₀ hs
      (leftRegularTestEnvelopingAction I (R.expChartEnvelopingEquiv z) b)
    operatorTrace (integratedOperator τ μ q) = operatorTrace (integratedOperator π μ s) := by
  dsimp only
  obtain ⟨hfin, hS⟩ := R.integratedOperator_range_fullSlice_average (χ := χ) h₀ hs μ ν π hπ f ha
  obtain ⟨_, hT⟩ := R.integratedOperator_range_fullSlice_average (χ := χ) h₀ hs μ ν τ hτ f ha
  exact operatorTrace_integratedOperator_of_projector π τ μ _ _ hπ hτ hS hT hfin
    A hA hAK hAL (Pz(τ, z)) hz hAz hzK hzL
    (fun x y hxy => R.integratedOperator_fullSliceEnveloping h₀ hs μ τ hτ z _ x.val y hxy)

end Langlands.RealReductive.RealReductiveGroup
