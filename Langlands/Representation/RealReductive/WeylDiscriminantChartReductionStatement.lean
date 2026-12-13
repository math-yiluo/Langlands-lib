import Langlands.Representation.RealReductive.WeylDiscriminantWeightIntegrableStatement
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set Topology Filter Metric
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Sufficient local parametrizations for a polynomial bound on weighted volumes
of Cartan length balls. The common polynomial map counts all branches at once. -/
def RealReductiveGroup.HasWeylDiscriminantCharts
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) : Prop :=
  ∃ (E F : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (p : E → F) (π : E → R.zeroGroup),
    (∀ l : Module.Dual ℝ F, (fun y => l (p y)) ∈ polynomialFunctions E) ∧
    ∃ (m : ℕ) (K C b : ℝ), 0 < K ∧ 0 < C ∧ 0 ≤ b ∧
    ∀ n : ℕ, ∃ (k : ℕ) (L : Fin k → F →ₗ[ℝ] F) (z : Fin k → (Fin m → ℝ) → F),
      (k : ℝ) ≤ C * (n + 1 : ℝ) ^ b ∧
      ∀ x : R.zeroGroup, R.IsRegular (x : G) → R.cartanLength (x : G) < n + 1 →
        ∃ (i : Fin k) (φ : (Fin m → ℝ) → R.zeroGroup) (ψ : (Fin m → ℝ) → (Fin m → ℝ)),
          Continuous φ ∧ φ 0 = x ∧ (∀ U ∈ 𝓝 0, φ '' U ∈ 𝓝 x) ∧
          (∃ V ∈ 𝓝 0, ∀ T ⊆ V, MeasurableSet T → μ (φ '' T) ≤ ENNReal.ofReal K * volume T) ∧
          (∀ᶠ t in 𝓝 0, ∃ y, π y = φ t ∧ L i (p y) = z i (ψ t) ∧
            Function.Injective (L i ∘ fderiv ℝ p y)) ∧
          ‖ψ 0‖ < 1 ∧ ContDiffAt ℝ 1 ψ 0 ∧
          RealReductiveGroup.sphericalXi d (x : G) < C * (n + 1 : ℝ) ^ b *
            |(fderiv ℝ ψ 0).det| * Real.sqrt |R.weylDiscriminant (x : G)|

/-- Reduction of weighted integrability to local coordinates on the regular locus. -/
def WeylDiscriminantChartReductionStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  (R.IsInnerType → ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup),
    μ.IsHaarMeasure → R.HasWeylDiscriminantCharts d μ) →
  WeylDiscriminantWeightIntegrableStatement R

end Langlands.RealReductive
