import Langlands.Representation.Archimedean.CoverSchwartzSeminormTopology
import Langlands.Representation.Archimedean.CoverSchwartzConvolution
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Summing mixed derivatives on a finite central cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive MeasureTheory Filter
open scoped Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] (p : E →* G)
  [MeasurableSpace E] (μ : Measure E)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p
local notation "S" => CoverSchwartzSpace R p μ

/-- The canonical continuous mixed orbit derivative of a Schwartz function. -/
def coverSchwartzOrbitDerivative (f : S) (w : List Dir) : E × E → ℂ :=
  iteratedRightDerivative Γ w (coverLeftRightOrbit f.val)

local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ
local notation "W" => coverWeightedDerivative R p

/-- Any family satisfying the orbit differentiation rule agrees with the
canonical words. -/
theorem coverSchwartzOrbitDerivative_eq (f : S) (D : List Dir → E × E → ℂ)
    (h₀ : D [] = coverLeftRightOrbit f.val)
    (hd : ∀ i w z, HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
      (D (i :: w) z) 0) (w : List Dir) :
    O f w = D w := by
  induction w with
  | nil => exact h₀.symm
  | cons i w ih =>
      change rightDerivative (Γ i) (O f w) = _
      rw [ih]
      funext z
      exact (hd i w z).deriv

/-- The canonical words satisfy the continuity, differentiation and weighted
integrability properties of the Schwartz space. -/
theorem coverSchwartzOrbitDerivative_spec (f : S) :
    (∀ w, Continuous (O f w)) ∧
      (∀ i w z, HasDerivAt (fun t : ℝ => O f w (z * Γ i (Multiplicative.ofAdd t)))
        (O f (i :: w) z) 0) ∧
      ∀ w m, MemLp (W m (O f w)) 1 μ := by
  obtain ⟨D, h₀, hc, hd, hL⟩ := f.property
  simp_rw [coverSchwartzOrbitDerivative_eq R p μ f D h₀ hd]
  exact ⟨hc, hd, hL⟩

variable (f : ℕ → CoverSchwartzSpace R p μ)

private def orbitDerivativeSum (w : List Dir) (z : E × E) : ℂ :=
  ∑' n : ℕ, O (f n) w z

private def weightedDerivativeSum (w : List Dir) (m : ℕ) : Lp ℂ 1 μ :=
  ∑' n : ℕ, (L w m (f n) : Lp ℂ 1 μ)

local notation "D" => orbitDerivativeSum R p μ f
local notation "Lsum" => weightedDerivativeSum R p μ f

private theorem coeFn_coverSchwartzDerivative_tsum (w : List Dir) (m : ℕ)
    (h : Summable fun n : ℕ => ‖(L w m (f n) : Lp ℂ 1 μ)‖) :
    (Lsum w m : E → ℂ) =ᵐ[μ] W m (D w) := by
  have hcoe (n : ℕ) : (L w m (f n) : E → ℂ) =ᵐ[μ] W m (O (f n) w) :=
    MemLp.coeFn_toLp ((coverSchwartzOrbitDerivative_spec R p μ (f n)).2.2 w m)
  have hsum : (Lsum w m : E → ℂ) =ᵐ[μ] fun g : E =>
      ∑' n : ℕ, (L w m (f n) : Lp ℂ 1 μ) g :=
    Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr h)
  filter_upwards [hsum, eventually_countable_forall.mpr hcoe] with g hg hng
  simp only [hg, hng]
  change (∑' n : ℕ, (coverAlgebraicScale R p g : ℂ) ^ m * O (f n) w (1, g)) =
    (coverAlgebraicScale R p g : ℂ) ^ m * ∑' n : ℕ, O (f n) w (1, g)
  exact tsum_mul_left

variable (bound : List (R.lieAlgebra ⊕ R.lieAlgebra) → ℕ → ℝ)
  (hs : ∀ w, Summable (bound w))
  (hd : ∀ w n z, ‖coverSchwartzOrbitDerivative R p μ (f n) w z‖ ≤ bound w n)
  (hL : ∀ w m, Summable fun n : ℕ => ‖coverSchwartzDerivativeCLM R p μ w m (f n)‖)

include bound hs hd hL

private theorem coverSchwartzDerivativeSeries_spec :
    (∀ w : List Dir, Continuous (D w)) ∧
      (∀ (i : Dir) (w : List Dir) (z : E × E),
        HasDerivAt (fun t : ℝ => D w (z * Γ i (Multiplicative.ofAdd t)))
        (D (i :: w) z) 0) ∧
      ∀ (w : List Dir) (m : ℕ), MemLp (W m (D w)) 1 μ := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact continuous_tsum (fun n => (coverSchwartzOrbitDerivative_spec R p μ (f n)).1 w)
      (hs w) (hd w)
  · intro i w z
    have hderiv (n : ℕ) (t : ℝ) : HasDerivAt
        (fun s : ℝ => O (f n) w (z * Γ i (Multiplicative.ofAdd s)))
        (O (f n) (i :: w) (z * Γ i (Multiplicative.ofAdd t))) t :=
      R.hasDerivAt_coverOrbit_at p i
        ((coverSchwartzOrbitDerivative_spec R p μ (f n)).2.1 i w) z t
    have hzero : Summable (fun n : ℕ =>
        O (f n) w (z * Γ i (Multiplicative.ofAdd (0 : ℝ)))) :=
      (hs w).of_norm_bounded (fun n => hd w n _)
    have h := hasDerivAt_tsum (hs (i :: w)) hderiv
      (fun n t => hd (i :: w) n (z * Γ i (Multiplicative.ofAdd t))) hzero 0
    have e : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
    simpa only [orbitDerivativeSum, e, map_one, mul_one] using h
  · intro w m
    exact (memLp_congr_ae (coeFn_coverSchwartzDerivative_tsum R p μ f w m (hL w m))).1
      (Lp.memLp (Lsum w m))

/-- The pointwise sum is Schwartz when every derivative has a summable global
bound and every weighted `L¹` coordinate has summable norms. -/
def coverSchwartzSeries : S :=
  ⟨fun g => ∑' n, (f n).val g,
    ⟨D, rfl, coverSchwartzDerivativeSeries_spec R p μ f bound hs hd hL⟩⟩

local notation "F" => coverSchwartzSeries R p μ f bound hs hd hL

/-- The series converges to the pointwise sum in the Schwartz topology. -/
theorem hasSum_coverSchwartzSeries : HasSum f F := by
  have hcoord (w : List Dir) (m : ℕ) : L w m F = Lsum w m := by
    have hae := coeFn_coverSchwartzDerivative_tsum R p μ f w m (hL w m)
    obtain ⟨_, hd', hL'⟩ := coverSchwartzDerivativeSeries_spec R p μ f bound hs hd hL
    change coverSchwartzDerivative R p μ w m F = _
    rw [coverSchwartzDerivative_eq_toLp R p μ F D rfl hd' w m (hL' w m)]
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hL' w m)).trans hae.symm
  change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, f n) _
    (@nhds S (⨅ w : List Dir, ⨅ m : ℕ,
      TopologicalSpace.induced (coverSchwartzDerivative R p μ w m) inferInstance) F)
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def]
  intro w m
  change Tendsto (fun s : Finset ℕ => L w m (∑ n ∈ s, f n)) _ (𝓝 (L w m F))
  simp only [map_sum, hcoord]
  exact (hL w m).of_norm.hasSum

end Langlands.Archimedean
