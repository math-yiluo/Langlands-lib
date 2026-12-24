import Langlands.Analysis.Meromorphic.RootHyperplanePoles
import Langlands.Analysis.SeveralComplex.RealSliceIdentity

/-! # Removing real root hyperplane poles on a finite compact type -/

noncomputable section

open Filter Set Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open scoped Topology Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

/-- Limit through the common domain of the meromorphic coefficients. -/
def axisExtension {n : ℕ} {V : Type v} [NormedAddCommGroup V]
    (F : (Fin n → ℂ) → V) (D : Set (Fin n → ℂ)) (z : Fin n → ℂ) : V :=
  limUnder (𝓝[D] z) F

/-- Boundedness on the regular imaginary parameters removes hyperplane poles
of a finite-dimensional family at every imaginary parameter. -/
def AxisRemovableStatement : Prop :=
  ∀ {n : ℕ} {ι : Type u} (l : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ),
    (∀ k (x : Fin n → ℝ), (l k (fun j => (x j : ℂ))).im = 0) →
    (∀ k, ∃ x : Fin n → ℝ, l k (fun j => (x j : ℂ)) ≠ 0) →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      (F : (Fin n → ℂ) → V) (D : Set (Fin n → ℂ)), IsOpen D → Dense D →
      Dense (realSlice 0 ⁻¹' D) → IsHolomorphicOn 𝓘(ℂ, Fin n → ℂ) F D →
      (∀ L : StrongDual ℂ V, HasRootHyperplanePoles l univ (fun z => L (F z)) D) →
      ∀ C : ℝ, (∀ x : Fin n → ℝ, realSlice 0 x ∈ D → ‖F (realSlice 0 x)‖ ≤ C) →
      let G := axisExtension F D
      EqOn G F D ∧ AnalyticOnNhd ℂ G (D ∪ range (realSlice 0)) ∧
      (∀ z ∈ D ∪ range (realSlice 0), Tendsto F (𝓝[D] z) (𝓝 (G z))) ∧
      AnalyticOnNhd ℝ (G ∘ realSlice 0) univ ∧ ∀ x, ‖G (realSlice 0 x)‖ ≤ C

end Langlands.Stabilization.Local.WeightedReal
