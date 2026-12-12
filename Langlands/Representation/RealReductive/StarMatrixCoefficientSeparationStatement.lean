import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Separation of compactly supported functions by matrix coefficients -/

namespace Langlands.RealReductive

open MeasureTheory

set_option autoImplicit false

universe v w

/-- If `G` has a continuous faithful finite-dimensional matrix representation taking `adj g`
to the adjoint matrix, the entries of all continuous matrix representations with that property
separate continuous compactly supported functions by integration. -/
def StarMatrixCoefficientSeparationStatement (G : Type v) [Group G] [TopologicalSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ adj : G → G,
    (∃ (ι : Type w) (hFin : Fintype ι) (hEq : DecidableEq ι),
      letI := hFin
      letI := hEq
      ∃ ρ : G →* Matrix ι ι ℂ,
        Continuous ρ ∧ Function.Injective ρ ∧ ∀ g, ρ (adj g) = star (ρ g)) →
  ∀ μ : Measure G, IsFiniteMeasureOnCompacts μ → μ.IsOpenPosMeasure →
  ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    (∀ (ι : Type w) [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ),
      Continuous ρ → (∀ g, ρ (adj g) = star (ρ g)) →
      ∀ i j, (∫ g, f g * ρ g i j ∂μ) = 0) → f = 0

end Langlands.RealReductive
