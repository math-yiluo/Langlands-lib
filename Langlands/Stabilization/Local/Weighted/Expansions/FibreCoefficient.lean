import Langlands.Stabilization.Local.Weighted.Expansions.HeightAxes
import Mathlib.Algebra.Exact.Basic

/-! # The coefficient identity on all heights above a twisting point -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Spectral MeasureTheory WeightedPadic HarmonicAnalysis
open scoped Spectral

universe v r

set_option maxHeartbeats 1800000 in
/-- MW III.2.6(1) for transported inducing families, starting from the exact
sequence of height lattices. The restriction and finite support are uniform
over the height fibre of the twisting point. -/
def FibreCoefficientStatement : Prop :=
  ∀ {E X Y : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {Λ : AddSubgroup E} {M : AddSubgroup X} {N : AddSubgroup Y}
    {D : Type} [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [TotallyDisconnectedSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)],
    FullLattice Λ → FullLattice M → FullLattice N →
    ∀ (i : M →+ Λ) (p : Λ →+ N), Function.Injective i → Function.Surjective p →
    Function.Exact i p →
    ∀ (h : D →* Multiplicative N) (K : OpenSubgroup D),
    IsCompact (K : Set D) → Function.Surjective h → h.ker = K.toSubgroup →
    ∀ (μ : Measure D) [μ.IsHaarMeasure]
      (dq : Measure (RealTorus M)) [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
      (du : Measure (RealTorus N)) [du.IsAddHaarMeasure] [IsProbabilityMeasure du]
      (dt : Measure (RealTorus Λ)) [dt.IsAddHaarMeasure] [IsProbabilityMeasure dt],
    ∃ e : Λ ≃+ M × N, (∀ m, e (i m) = (m, 0)) ∧ (∀ x, (e x).2 = p x) ∧
      ∃ S : HeightAxes e h K μ dq du dt, ∀ (d : D)
        {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
        [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
        [LocallyCompactSpace G] [LocallyCompactSpace H]
        [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
        (A : (S.toAxes d).InducingModel.{v,r} (S.toDual d) G H) (f : SchwartzBruhat H),
        ∃ g : SchwartzBruhat G, (∀ y, g y = f (A.T.j y)) ∧
          (Function.support (A.target f)).Finite ∧
          ∀ x : Λ, p x = (h d).toAdd →
            heightCoefficient dq (A.source g) (e x).1 =
              (μ.real (K : Set D) : ℂ)⁻¹ *
                ∑ᶠ χ : K →* ℂˣ, (S.extend χ d : ℂ)⁻¹ *
                  heightCoefficient dt (A.target f χ) x

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.FibreCoefficientStatement
