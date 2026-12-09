import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The weight-`ν` space annihilated by all the given positive compact root spaces. -/
private def compactHighestWeightSpace (R : RealReductiveGroup 𝔸 G)
    {V : Type w} [AddCommGroup V] [Module ℂ V] (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (Δₖ : Set (𝔱 →ₗ[ℝ] ℂ)) (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν : 𝔱 →ₗ[ℝ] ℂ) : Submodule ℂ V :=
  (⨅ X : 𝔱, LinearMap.ker
    (dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) - ν X • LinearMap.id)) ⊓
  ⨅ α ∈ Δₖ, ⨅ Y : R.rootSpace 𝔱 α, LinearMap.ker (dπ (Y : R.complexLieAlgebra))

private def hasLowestKType (R : RealReductiveGroup 𝔸 G)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (π : HilbertRepresentation.{v, w} G) : Prop :=
  let Δ := R.positiveRootsOfForm 𝔱 lam
  let Δₖ : Set (𝔱 →ₗ[ℝ] ℂ) := {α ∈ Δ | R.IsCompactRoot 𝔱 α}
  let low := lam + RealReductiveGroup.rho Δ - (2 : ℝ) • RealReductiveGroup.rho Δₖ
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
    IsHarishChandraModuleOf R π.toFrechet ρ dπ →
    Module.finrank ℂ (compactHighestWeightSpace R 𝔱 Δₖ dπ low) = 1 ∧
    ∀ ν : 𝔱 →ₗ[ℝ] ℂ, compactHighestWeightSpace R 𝔱 Δₖ dπ ν ≠ ⊥ →
      ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧ ν = low + roots.sum

/-- On connected `⁰G`, the lowest `K`-type of a discrete series with regular parameter `lam`
has highest weight `lam + ρ - 2ρₖ` for the positive roots of `lam` and occurs once.
All the other `K`-type highest weights differ from it by sums of positive roots. -/
def DiscreteSeriesLowestKTypeStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (hR : R.IsInnerType) (_ : ConnectedSpace R.zeroGroup),
    let R₀ := R.zeroReductive hR
    ∀ [MeasurableSpace R₀.zeroGroup] [BorelSpace R₀.zeroGroup]
      (μ : Measure R₀.zeroGroup), μ.IsHaarMeasure →
    ∀ (𝔱 : LieSubalgebra ℝ R₀.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ)
      (π : HilbertRepresentation.{v, w} R.zeroGroup), R₀.IsDiscreteSeriesOfParameter 𝔱 lam μ π →
      hasLowestKType R₀ 𝔱 lam π

end Langlands.RealReductive
