import Langlands.Analysis.ShrinkingSupportIntegral
import Langlands.Representation.RealReductive.CartanOrbitalIntegration
import Langlands.Representation.RealReductive.CartanOrbitalNormalization

/-! # Vanishing and convergence of ambient Cartan fibre sums -/

open Filter Function Langlands.QuotientIntegration MeasureTheory Set Topology
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (R.cartanSubgroup h))) [SFinite ν] [IsFiniteMeasureOnCompacts ν]

/-- The fibre sums annihilate tests with zero regular full-centralizer orbital integrals. -/
theorem integral_mul_cartanFiberSum_eq_zero_of_orbitalIntegralOn
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    {b : A → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport (fun s : R.cartanSubgroup h => b (R.toUnits (s : G) : A)))
    (hreg : ∀ s ∈ tsupport (fun s : R.cartanSubgroup h => b (R.toUnits (s : G) : A)),
      R.IsRegular (s : G)) {F : R.zeroGroup → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hzero : ∀ γ : R.zeroGroup, R.IsRegular (γ : G) → ∀ m : OrbitalMeasureData μ γ,
      orbitalIntegralOn m F = 0) :
    (∫ g, F g * (R.cartanFiberSum hR hh b g : ℂ) ∂μ) = 0 := by
  rw [R.integral_mul_cartanFiberSum μ μH ν hν hR hh hb hc hreg hF hFc]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
  change ((b (R.toUnits (s : G) : A) * |R.weylDiscriminant (s : G)| : ℝ) : ℂ) *
    (∫ q, F (R.cartanConjOrbit hR hh (q, s)) ∂ν) = 0
  by_cases hs : R.IsRegular (s : G)
  · obtain ⟨m⟩ := R.nonempty_orbitalMeasureData_of_isRegular hR μ hs
    obtain ⟨c, -, -, -, hnorm⟩ := R.exists_cartanOrbital_normalization hR hh hs μ m μH ν hν
    rw [hnorm F hF, hzero _ hs m, mul_zero, mul_zero]
  · have hbzero : b (R.toUnits (s : G) : A) = 0 := by
      by_contra hn
      exact hs (hreg s (subset_tsupport _ hn))
    simp [hbzero]

/-- The pairing with the smooth fibre sums converges to the Cartan orbital integral when
the discriminant-weighted Cartan traces have unit mass and concentrate at a regular point. -/
theorem tendsto_integral_mul_cartanFiberSum
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    {t : R.cartanSubgroup h} (ht : R.IsRegular (t : G)) {b : ℕ → A → ℝ}
    (hb : ∀ n, Continuous (b n)) (hb0 : ∀ n a, 0 ≤ b n a)
    (hc : ∀ n, HasCompactSupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)))
    (hreg : ∀ n, ∀ s ∈ tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)),
      R.IsRegular (s : G))
    (h1 : ∀ n, ∫ s : R.cartanSubgroup h,
      b n (R.toUnits (s : G) : A) * |R.weylDiscriminant (s : G)| ∂μH = 1)
    (hs : ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop,
      tsupport (fun s : R.cartanSubgroup h => b n (R.toUnits (s : G) : A)) ⊆ U)
    {F : R.zeroGroup → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => ∫ g, F g * (R.cartanFiberSum hR hh (b n) g : ℂ) ∂μ) atTop
      (𝓝 (∫ q, F (R.cartanConjOrbit hR hh (q, t)) ∂ν)) := by
  let c (n : ℕ) (s : R.cartanSubgroup h) : ℝ := b n (R.toUnits (s : G) : A)
  let d (s : R.cartanSubgroup h) := |R.weylDiscriminant (s : G)|
  let w (n : ℕ) (s : R.cartanSubgroup h) := c n s * d s
  let f (s : R.cartanSubgroup h) := ∫ q, F (R.cartanConjOrbit hR hh (q, s)) ∂ν
  let U : Set (R.cartanSubgroup h) := {s | R.IsRegular (s : G)}
  have hU : IsOpen U := R.isOpen_regularZeroGroup.preimage continuous_subtype_val
  have hcd : Continuous d := R.continuous_weylDiscriminant.abs.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have hcc (n : ℕ) : Continuous (c n) := (hb n).comp
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have hw (n : ℕ) : Continuous (w n) := (hcc n).mul hcd
  have hwc (n : ℕ) : HasCompactSupport (w n) := (hc n).mul_right
  have hws (V : Set (R.cartanSubgroup h)) (hV : V ∈ 𝓝 t) :
      ∀ᶠ n in atTop, tsupport (w n) ⊆ V :=
    (hs V hV).mono fun _ hn => tsupport_mul_subset_left.trans hn
  have hf : ContinuousOn f U := fun s hs' =>
    (R.continuousAt_integral_cartanConjOrbit ν hR hh hF hFc hs').continuousWithinAt
  have hlim := Langlands.Analysis.tendsto_integral_smul_of_shrinking_support
    μH hU (show t ∈ U from ht) hf hw hwc (fun n s => mul_nonneg (hb0 n _) (abs_nonneg _)) h1 hws
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  change _ = ∫ g : R.zeroGroup, F g * (R.cartanFiberSum hR hh (b n) g : ℂ) ∂μ
  rw [R.integral_mul_cartanFiberSum μ μH ν hν hR hh (hb n) (hc n) (hreg n) hF hFc]
  simp only [Complex.real_smul, w, c, d, f]

end Langlands.RealReductive.RealReductiveGroup
