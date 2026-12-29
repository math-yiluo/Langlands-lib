import Langlands.Stabilization.Local.SpectralMeasure
import Langlands.Stabilization.Local.Weighted.Expansions.DualHaar

/-! # The vertical dual parametrization in III.2.6 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory Spectral
open scoped Spectral

universe u v

/-- A surjective height with compact open kernel identifies the spectral torus
with the annihilator of that kernel, including the scale of Haar measure. -/
def HeightDualStatement : Prop :=
  ∀ {D : Type u} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)]
    {V : Type v} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}, FullLattice Λ →
    ∀ (K : OpenSubgroup D), IsCompact (K : Set D) →
    ∀ (h : D →* Multiplicative Λ), Function.Surjective h → h.ker = K.toSubgroup →
    ∃ w : RealTorus Λ → PontryaginDual D, Continuous w ∧ Function.Injective w ∧
      (∀ t y, (w t y : ℂ) = phase (h y).toAdd t) ∧
      (∀ s t, w (s + t) = w s * w t) ∧
      Set.range w = (dualLevel K : Set (PontryaginDual D)) ∧
      ∀ (du : Measure (RealTorus Λ)) [du.IsAddHaarMeasure] [IsProbabilityMeasure du]
        (ν : Measure (PontryaginDual D)) [ν.IsHaarMeasure],
        let L := (dualLevel K : Set (PontryaginDual D))
        ν.restrict L = ν L • du.map w

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.HeightDualStatement
