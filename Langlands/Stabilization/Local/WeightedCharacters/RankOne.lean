import Langlands.Stabilization.Local.WeightedCharacters.PairedRatio
import Langlands.Stabilization.Local.WeightedCharacters.MaximalWeight
import Langlands.TraceFormula.TwistedDiscrete.WeightedGrowth
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # The sum over opposite weights on a measured line -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Global.FunctionalEquationComparison
open Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory _root_.Polynomial

universe u v

/-- A pair of opposite weights. In a unit coordinate the differential of
one weight is `slope` and that of the other is its negative. -/
structure OppositeWeights (ι : Type v) (N : ι → ℕ) where
  slope : ℝ
  ne : slope ≠ 0
  p : ι → ℂ[X]
  L : ℂ → ℂ
  M : ℂ → ℂ
  forward : HasPartialL N p L
  backward : HasPartialL N (fun i => (p i).map (starRingEnd ℂ)) M

variable {ι : Type v} {N : ι → ℕ} {I : Type u} [Fintype I]

/-- The symmetric derivative in the scalar argument, in meromorphic normal form
so that removable singularities receive their analytic values. -/
def OppositeWeights.regularPair (D : OppositeWeights ι N) : ℂ → ℂ :=
  toMeromorphicNFOn (pairedLogDeriv (weightRatio D.L) (weightRatio D.M)) Set.univ

/-- The sum with both signs, before removing singularities. -/
def rankOneSum (D : I → OppositeWeights ι N) (z : ℂ) : ℂ :=
  ∑ i, (maximalWeight |(D i).slope| (D i).L ((D i).slope * z) +
    maximalWeight |(D i).slope| (D i).M (-((D i).slope * z)))

/-- The unramified character on the line, grouping opposite weights before evaluation. -/
def rankOne (D : I → OppositeWeights ι N) (z : ℂ) : ℂ :=
  ∑ i, (|(D i).slope| : ℝ) * (D i).regularPair ((D i).slope * z)

/-- Mœglin–Waldspurger X.4.1, pp. 1178–1179 and 1182–1183. The rank-one
character extends holomorphically across the imaginary axis. A weighted
integrability bound for each symmetric scalar derivative suffices for the sum. -/
def RankOneStatement : Prop :=
  ∀ {ι : Type v} {N : ι → ℕ}, (∀ i, 1 < N i) →
    ∀ {I : Type u} [Fintype I] (D : I → OppositeWeights ι N),
    Meromorphic (rankOne D) ∧ MeromorphicEq (rankOne D) (rankOneSum D) ∧
    (∀ z : ℂ, z.re = 0 → AnalyticAt ℂ (rankOne D) z) ∧
    ∀ (n : I → ℕ), (∀ i, WeightedL1 volume
      (fun x : ℝ => (D i).regularPair (x * Complex.I)) (n i)) →
    ∀ (μ : Measure ℝ) [μ.IsAddHaarMeasure],
      WeightedL1 μ (fun x : ℝ => rankOne D (x * Complex.I)) (Finset.univ.sup n)

end Langlands.Stabilization.Local.WeightedCharacters
