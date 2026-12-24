import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement
import Langlands.Stabilization.Local.WeightedReal.PolynomialLogIntegral

/-! # Continuous extension of a reduced real weight integral -/

noncomputable section

open Classical Filter MeasureTheory Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A polynomial in the logarithms of the norms gives an integrable density at
all parameters and a continuous integral. On the regular locus, the input
weight needs the exponential formula only away from polynomial zeros. -/
def ReducedWeightIntegralStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (Λ : StrongDual ℝ a)
    (I : Type) [Fintype I] (b : Finset E → I → ℂ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (F : I → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Y : Type*) [TopologicalSpace Y] : Prop :=
  IsRootSet R → IsLeviSpace R a → Λ ∈ weightRegular R a →
  let n := Module.finrank ℝ (relativeSpace R a)
  ∃ B : (Fin n → I) → ℂ, ∀ (d : ℕ) (p : Y → ∀ i, V → F i),
    (∀ i, Continuous fun z : Y × V => p z.1 i z.2) →
    (∀ y i, PolynomialOnLines d (p y i)) → (∀ y i, ∃ x, p y i x ≠ 0) →
    ∀ (A : Y → V → ℂ), Continuous (Function.uncurry A) →
    ∀ (K U : Set V), IsCompact K → MeasurableSet U → U ⊆ K →
    let v := fun y x => A y x * ∑ j : Fin n → I, B j * (∏ k, Real.log ‖p y (j k) x‖ : ℝ)
    (∀ y, IntegrableOn (v y) U μ) ∧ Continuous (fun y => ∫ x in U, v y x ∂μ) ∧
    ∀ (S : Set Y) (w : Y → V → ℂ),
      (∀ y ∈ S, ∀ x ∈ U, (∀ i, p y i x ≠ 0) →
        ∃ c : Finset E → StrongDual ℝ a → ℂ, IsFamily R a c ∧
          (∀ P ∈ parabolics R a, ∀ t : ℝ,
            c P (t • Λ) = Complex.exp ((∑ i, b P i * Real.log ‖p y i x‖) * t)) ∧
          w y x = familyZeroValue R a c) →
      (∀ y ∈ S, IntegrableOn (fun x => A y x * w y x) U μ ∧
        (fun x => A y x * w y x) =ᵐ[μ.restrict U] v y) ∧
      ∀ y₀ : Y, Tendsto (fun y => ∫ x in U, A y x * w y x ∂μ) (𝓝[S] y₀)
        (𝓝 (∫ x in U, v y₀ x ∂μ))

#check ReducedWeightIntegralStatement

end Langlands.Stabilization.Local.WeightedReal
