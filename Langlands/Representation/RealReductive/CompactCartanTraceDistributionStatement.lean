import Langlands.Representation.RealReductive.BlattnerModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

open MeasureTheory RealReductiveGroup

/-- The compact Weyl numerator of a regular character on an exponential slice,
tested against functions for which the expansion is absolutely summable. -/
def CompactCartanTraceDistributionStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
  ∀ P : Set (𝔱 →ₗ[ℝ] ℂ), R.IsPositiveSystem 𝔱 P →
  ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
  ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
    IsHarishChandraModuleOf R π.toFrechet ρ d →
  ∀ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π 1 μ Θ →
  ∀ θ : 𝔱 → ℂ, (∀ (X : 𝔱) (g : R.zeroGroup), (g : G) = R.exp X → θ X = Θ g) →
  let C := R.compactPositiveRoots P
  ∀ m : (𝔱 →ₗ[ℝ] ℂ) → ℂ,
    (∀ ν, ¬ R.IsAnalyticallyIntegral 𝔱 ν → m ν = 0) →
    (∀ ν, R.IsCompactCartanDominantIntegralWeight 𝔱 P ν →
      m ν = (Module.finrank ℂ (R.compactCartanHighestWeightSpace C d ν) : ℂ)) →
    (∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱))
        (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) (ν : 𝔱 →ₗ[ℝ] ℂ),
      m (R.weylAct 𝔱 n hn' (ν + rho C) - rho C) =
        ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) * m ν) →
  ∀ [MeasurableSpace 𝔱] [BorelSpace 𝔱] (dx : Measure 𝔱), dx.IsAddHaarMeasure →
  ∀ f : 𝔱 → ℂ, Continuous f → HasCompactSupport f →
    (∀ X ∈ tsupport f, R.IsRegular (R.exp (X : R.lieAlgebra))) →
    let a := fun ν : 𝔱 →ₗ[ℝ] ℂ => m ν * ∫ X, f X * Complex.exp (ν X) ∂dx
    Summable a → HasSum a (∫ X, f X * θ X * ∏ᶠ α ∈ C, (1 - Complex.exp (-α X)) ∂dx)

end Langlands.RealReductive
