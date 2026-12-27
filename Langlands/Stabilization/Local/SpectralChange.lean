import Langlands.Stabilization.Local.Schwartz.FourierSeries
import Langlands.Stabilization.Local.WeightedPadic.HeightSupport
import Langlands.Stabilization.Local.WeightedPadic.Phi

/-! # Fourier coefficients under a change of full height lattice -/

noncomputable section
open MeasureTheory
namespace Langlands.Stabilization.Local
open Spectral WeightedPadic

universe u v

def SpectralChangeStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    {W : Type v} [AddCommGroup W] [Module ℝ W] {Γ : AddSubgroup W}
    (e : Λ ≃+ Γ), FullLattice Λ → FullLattice Γ →
    ∃ d : RealTorus Γ →+ RealTorus Λ, DualProjection e.toAddMonoidHom d ∧
      (∀ d', DualProjection e.toAddMonoidHom d' → d' = d) ∧
      Continuous d ∧ Function.Bijective d ∧
      ∀ (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
        (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ],
        MeasurePreserving d τ σ ∧ ∀ (J : RealTorus Λ → ℂ) (x : Λ),
          Schwartz.torusCoefficient τ (J ∘ d) (e x) = WeightedPadic.heightCoefficient σ J x

end Langlands.Stabilization.Local
