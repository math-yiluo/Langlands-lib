import Langlands.Stabilization.Local.SpectralMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Splitting the torus integral in III.2.6 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory Spectral
open scoped Spectral

universe u v r

/-- A splitting of the height lattice gives the two axes of integration,
with the specified phase and the product of Haar probabilities. -/
def TorusSplittingStatement : Prop :=
  ∀ {H : Type u} [AddCommGroup H] [Module ℝ H] {Λ : AddSubgroup H}
    {X : Type v} [AddCommGroup X] [Module ℝ X] {M : AddSubgroup X}
    {Y : Type r} [AddCommGroup Y] [Module ℝ Y] {N : AddSubgroup Y},
    FullLattice Λ → FullLattice M → FullLattice N →
    ∀ (e : Λ ≃+ M × N),
    ∃ j : RealTorus M × RealTorus N ≃ᵐ RealTorus Λ,
      Continuous j ∧ Continuous j.symm ∧
      (∀ p q, j (p + q) = j p + j q) ∧
      (∀ x s t, phase x (j (s, t)) = phase (e x).1 s * phase (e x).2 t) ∧
      ∀ (ds : Measure (RealTorus M)) [ds.IsAddHaarMeasure] [IsProbabilityMeasure ds]
        (dt : Measure (RealTorus N)) [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt]
        (dm : Measure (RealTorus Λ)) [dm.IsAddHaarMeasure] [IsProbabilityMeasure dm],
        MeasurePreserving j (ds.prod dt) dm

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TorusSplittingStatement
