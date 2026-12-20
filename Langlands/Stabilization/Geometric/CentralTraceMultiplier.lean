import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Trace

/-! # Trace multipliers on central translates of the unipotent set -/

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive
open scoped Manifold ContDiff

universe u v w t

namespace Langlands.Stabilization.Geometric

/-- A class function separating two central translates in an ambient group `H`.
Its pullback to `G` preserves compactly supported smooth bi-`K`-finite tests.
The smoothness hypothesis is on ordinary matrix coefficients in trace form. -/
def CentralTraceMultiplierStatement
    (H : Type u) [Group H] (V : Type v) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : H →* Module.End ℂ V)
    (z y : H) (_hz : z ∈ Subgroup.center H) (_hy : y ∈ Subgroup.center H)
    (_hsz : (ρ z).IsSemisimple) (_hsy : (ρ y).IsSemisimple) (_hne : ρ z ≠ ρ y)
    (𝔸 : Type w) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type t) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (ι : G →* H)
    (_hsmooth :
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ∀ B : Module.End ℂ V, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun g => LinearMap.trace ℂ V (B * ρ (ι g)))) : Prop :=
  ∃ n : ℕ, let χ := fun h : H => LinearMap.trace ℂ V ((ρ z - ρ y) ^ n * ρ h)
    χ z ≠ χ y ∧
    (∀ h x : H, χ (x⁻¹ * h * x) = χ h) ∧
    (∀ c ∈ Subgroup.center H, ∀ u : H, IsNilpotent (ρ u - 1) → χ (c * u) = χ c) ∧
    (∀ f ∈ R.biKFiniteTestFunctions,
      (fun g => χ (ι g) * f g) ∈ R.biKFiniteTestFunctions ∧
      tsupport (fun g => χ (ι g) * f g) ⊆ tsupport f)

end Langlands.Stabilization.Geometric
