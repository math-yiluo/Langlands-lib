import Langlands.Representation.RealReductive.DiscreteSeriesCoefficientDecayStatement

/-! # Exponential decay of finite blocks of discrete series coefficients -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w x y

/-- Exponential decay relative to the spherical function, uniform on two fixed
finite-dimensional spaces of compact-finite vectors. The product of this
majorant with a spherical function of smaller exponential growth is integrable. -/
def DiscreteExponentialStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup],
    R.IsInnerType → ∀ (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    ∀ (π : HilbertRepresentation.{v,w} G) (χ : R.splitComponent →* ℂˣ),
      π.IsIrreducible → IsDiscreteSeries R π μ → Continuous χ →
      (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x) →
      ∀ {X : Type x} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
        {Y : Type y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
        (U : X →ₗ[ℂ] π.Space) (V : Y →ₗ[ℂ] π.Space),
        (∀ x, U x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) →
        (∀ y, V y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) →
        let Ξ := fun m : R.zeroGroup => sphericalXi d (m : G)
        let σ := fun m : R.zeroGroup => R.cartanLength (m : G)
        ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
          (∀ x y (m : R.zeroGroup), ‖⟪U x, π.action (m : G) (V y)⟫_ℂ‖ ≤
            C * ‖x‖ * ‖y‖ * (Ξ m * Real.exp (-b * σ m))) ∧
          ∀ ε : ℝ, ε < b → Integrable (fun m =>
            (Ξ m * Real.exp (-b * σ m)) * (Ξ m * Real.exp (ε * σ m))) μ

end Langlands.Stabilization.Local.WeightedReal
