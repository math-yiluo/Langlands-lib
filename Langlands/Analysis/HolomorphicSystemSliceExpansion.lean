import Langlands.Analysis.ConstantHolomorphicExpansion
import Langlands.Analysis.HolomorphicSystemAbsoluteSeries
import Langlands.Analysis.HolomorphicSystemSlices

/-! # Exponential-polynomial expansions in central and logarithmic coordinates -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In the first variables a finite exponential-polynomial expansion, whose coefficients
have absolute logarithmic series in the second variables. -/
def HasAbsoluteLogarithmicSliceSeries [DecidableEq κ]
    (r : κ → ℝ) (F : (ι ⊕ κ → ℂ) → E) : Prop :=
  ∃ (m : ℕ) (μ : Fin m → ι → ℂ) (d : Fin m → ι → ℕ)
      (g : Fin m → logarithmicDomain r → E),
    (∀ l, HasAbsoluteLogarithmicSeries r (g l)) ∧
      ∀ a (w : logarithmicDomain r),
        F (logarithmicSystemSlice a w) =
          ∑ l, coordinateExponentialMonomial (μ l) (d l) a • g l w

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (A : ι ⊕ κ → (κ → ℂ) → E →L[ℂ] E) (r : κ → ℝ)

local notation "B" => (fun j => A (Sum.inr j))
local notation "U" => ((fun z j => z (Sum.inr j)) ⁻¹' logarithmicDomain r)

/-- The coefficients of the exponential monomials in the first variables can be chosen
in the solution space in the second variables. -/
theorem exists_expPolynomial_logarithmicSystemSlices
    (hA : ∀ j, ContinuousOn (B j) (puncturedPolydisc r))
    {F : (ι ⊕ κ → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions
      (fun i z => A i (coordinateExp (fun j => z (Sum.inr j)))) U) :
    ∃ (m : ℕ) (μ : Fin m → ι → ℂ) (d : Fin m → ι → ℕ)
        (g : Fin m → logarithmicSystemSolutionSpace B r),
      ∀ a (w : logarithmicDomain r),
        F (logarithmicSystemSlice a w) =
          ∑ l, coordinateExponentialMonomial (μ l) (d l) a • (g l : logarithmicDomain r → E) w := by
  let base : logarithmicDomain r := ⟨fun j => ((r j - 1 : ℝ) : ℂ), fun j => by
    simp only [Complex.ofReal_re]
    exact sub_lt_self _ zero_lt_one⟩
  let V := logarithmicSystemSolutionSpace B r
  let ev (w : logarithmicDomain r) : V →ₗ[ℂ] E := (LinearMap.proj w).comp V.subtype
  have hinj : Function.Injective (ev base) := by
    intro f g h
    obtain ⟨f₀, hf₀, hf⟩ := f.property
    obtain ⟨g₀, hg₀, hg⟩ := g.property
    change (f : logarithmicDomain r → E) base = (g : logarithmicDomain r → E) base at h
    rw [← hf, ← hg] at h
    have hcont j := (hA j).comp continuous_coordinateExp.continuousOn (mapsTo_coordinateExp r)
    have heq := eqOn_of_mem_holomorphicSystemSolutions
      hf₀ hg₀ (convex_logarithmicDomain r) hcont base.property h
    apply Subtype.ext
    rw [← hf, ← hg]
    exact funext fun w => heq w.property
  obtain ⟨recover, hrecover⟩ :=
    (ev base).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let slice (a : ι → ℂ) : V :=
    ⟨fun w => F (logarithmicSystemSlice a w),
      ⟨_, mem_holomorphicSystemSolutions_logarithmicSystemSlice_right A r hF a, rfl⟩⟩
  obtain ⟨m, μ, d, v, hv⟩ := exists_expPolynomial_of_mem_constantHolomorphicSystemSolutions
    (mem_holomorphicSystemSolutions_logarithmicSystemSlice_left A r hF base.property)
  refine ⟨m, μ, d, fun l => recover (v l), fun a w => ?_⟩
  have h : ev base (slice a) = ∑ l, coordinateExponentialMonomial (μ l) (d l) a • v l := hv a
  have hslice : slice a = ∑ l, coordinateExponentialMonomial (μ l) (d l) a • recover (v l) := by
    calc
      slice a = recover (ev base (slice a)) := (DFunLike.congr_fun hrecover (slice a)).symm
      _ = _ := by rw [h, map_sum]; simp only [map_smul]
  change ev w (slice a) = ∑ l, coordinateExponentialMonomial (μ l) (d l) a • ev w (recover (v l))
  rw [hslice, map_sum]
  simp only [map_smul]

/-- If the logarithmic coefficients are continuous on the full polydisc, the coefficient
solutions in the second variables have absolute series on the entire logarithmic domain. -/
theorem hasAbsoluteLogarithmicSliceSeries_of_solution [DecidableEq κ]
    (hr : ∀ j, r j ≤ 0) (hA : ∀ j, ContinuousOn (B j) (logarithmicPolydisc r))
    {F : (ι ⊕ κ → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions
      (fun i z => A i (coordinateExp (fun j => z (Sum.inr j)))) U) :
    HasAbsoluteLogarithmicSliceSeries r F := by
  obtain ⟨m, μ, d, g, hg⟩ := exists_expPolynomial_logarithmicSystemSlices A r
    (fun j => (hA j).mono (fun _ hz k => (hz k).2)) hF
  exact ⟨m, μ, d, fun l => g l,
    fun l => hasAbsoluteLogarithmicSeries_on_polydisc_of_solution B hr hA (g l), hg⟩

end Langlands.Analysis
