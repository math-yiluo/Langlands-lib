import Langlands.Representation.RealReductive.LocalCartanOrbitalContinuityStatement

/-! # Smooth Haar density on injective exponential domains -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure RealReductiveGroup
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- On any open neighborhood of zero where the exponential has a smooth
ambient left inverse, its image is open and Haar integration in exponential
coordinates has a smooth density normalized to one at zero. -/
def ExponentialHaarPullbackStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ (h₀ : R.zeroGroup = ⊤) (V : Set R.lieAlgebra), IsOpen V → 0 ∈ V →
  ∀ L : A → A, (∀ X ∈ V, ContDiffAt ℝ ∞ L (R.toUnits (R.exp X) : A) ∧
      L (R.toUnits (R.exp X) : A) = (X : A)) →
    IsOpen (R.fullExp h₀ '' V) ∧
    ∀ [MeasurableSpace R.lieAlgebra] [BorelSpace R.lieAlgebra]
      (μ : Measure R.zeroGroup) [μ.IsHaarMeasure],
      ∃ (σ : Measure R.lieAlgebra) (_ : σ.IsAddHaarMeasure) (j : R.lieAlgebra → ℝ),
        ContDiffOn ℝ ∞ j V ∧ j 0 = 1 ∧
        ∀ f : R.zeroGroup → ℂ, Continuous f → HasCompactSupport f →
          tsupport f ⊆ R.fullExp h₀ '' V →
          (∫ g, f g ∂μ) = ∫ X in V, (j X : ℂ) * f (R.fullExp h₀ X) ∂σ

end Langlands.RealReductive
