import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.LefschetzFunctionStatement
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Matrix coordinates and Haar traces for Lefschetz functions on `GL_n(ℂ)` -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory
open scoped ContDiff Manifold

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

set_option autoImplicit false

universe w

/-- The maximal compact subgroup, matrix smoothness and Haar traces in the
linear real reductive and complex matrix group formulations agree. -/
def ComplexGroupLefschetzComparisonStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    (∀ a, R.dagger a = compactInvolution n a) →
    R.maximalCompact = (compactInvolution n).unitary ∧
    (∀ φ : ComplexGroup n → ℂ,
      (letI := moduleNormedRing (MatrixAlgebra n)
       letI := moduleNormedAlgebra (MatrixAlgebra n)
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ φ) →
      HasCompactSupport φ →
      IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ) ∧
    (∀ φ : ComplexGroup n → ℂ,
      (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
        fun g : ComplexGroup n => φ ((p.1 : ComplexGroup n) * g * (p.2 : ComplexGroup n)))).FG →
      IsBiFinite (compactInvolution n).unitary φ) ∧
    ∀ (μG : Measure (ComplexGroup n)), μG.IsHaarMeasure →
      ∃ μ : Measure (⊤ : Subgroup (ComplexGroup n)), μ.IsHaarMeasure ∧
        Measure.map (fun g : (⊤ : Subgroup (ComplexGroup n)) => (g : ComplexGroup n)) μ = μG ∧
        ∀ (V : HilbertRepresentation.{0, w} (ComplexGroup n)) (φ : ComplexGroup n → ℂ)
          (I : V.Space →L[ℂ] V.Space) (c : ℂ),
          HasTwistedTraceOn V.action (⊤ : Subgroup (ComplexGroup n)) μ φ I c ↔
          HasTrace V.action μG φ I c

end Langlands.RealReductive
