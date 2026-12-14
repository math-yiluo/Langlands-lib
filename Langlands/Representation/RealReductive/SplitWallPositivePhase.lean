import Langlands.Representation.RealReductive.RealCartanSplitWallTube
import Langlands.Representation.RealReductive.CartanChamberDenominatorSquare

/-! # Phase of the denominator on the positive split tube -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

open private divide_wall from Langlands.Representation.RealReductive.RealCartanRankOneRayDenominator

section Phase

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The phase determined by a simple zero, oriented towards positive normal coordinates. -/
def rankOneWallPhase (A : Y × ℝ → ℂ) : ℂ :=
  rankOneWallDerivative A 0 / (‖rankOneWallDerivative A 0‖ : ℂ)

omit [NormedSpace ℝ Y] in
theorem rankOneWallPhase_mul_norm (A : Y × ℝ → ℂ) :
    rankOneWallPhase A * ‖rankOneWallDerivative A 0‖ = rankOneWallDerivative A 0 := by
  unfold rankOneWallPhase
  by_cases h : rankOneWallDerivative A 0 = 0
  · simp [h]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

private theorem phase_of_positive_ray {A : Y × ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hz : ∀ y, A (y,0) = 0) (hd : rankOneWallDerivative A 0 ≠ 0)
    {c : ℂ} (hc : ∀ t : ℝ, 0 < t → A (0,t) = c * ‖A (0,t)‖) : rankOneWallPhase A = c := by
  obtain ⟨F,hF,he,hf⟩ := divide_wall ha hz
  have h (t : ℝ) (ht : 0 < t) : F (0,t) = c * ‖F (0,t)‖ := by
    have e := hc t ht
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      Complex.ofReal_mul, mul_left_comm c] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne') e
  have ht : Tendsto (fun t : ℝ => F (0,t)) (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  have heq : F 0 = c * ‖F 0‖ := by
    apply tendsto_nhds_unique ht
    exact (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht.norm)).congr'
      (eventually_mem_nhdsWithin.mono fun t ht => (h t ht).symm)
  unfold rankOneWallPhase
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd))).mpr (hf.symm ▸ heq)

end Phase

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {h : LieSubalgebra ℝ R.lieAlgebra} {X : R.cartanSliceSubalgebra h}
  (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X) (C : WeightBasis (R.cartanSliceSubalgebra h))
  {b : R.cartanSubgroup h}

theorem norm_cartanSliceDenominator (hh : R.IsThetaStableCartan h) (h₀ : R.zeroGroup = ⊤)
    (hk : (b : G) ∈ R.maximalCompact) (x : h) :
    ‖R.cartanSliceDenominator B C b x‖ = Real.sqrt |R.weylDiscriminant ((b : G) * R.cartanSlice h x)| := by
  let k : R.cartanCompactPart _ := ⟨b.val, b.property, hk⟩
  have he := R.norm_cartanSliceNormalizedNumerator B C k h₀ hh (fun _ => 1) x
  simpa only [cartanSliceNormalizedNumerator, cartanSliceDenominator, mul_one, norm_one, k] using! he

namespace RealCartanRootTriple

variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "D" => P.splitWallDenominator B b (C.rho X)

include hh hα hb in
set_option maxHeartbeats 1900000 in
theorem splitWallDenominator_eq_phase (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t → D (z,t) = rankOneWallPhase D *
      (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) := by
  obtain ⟨r, hr, hreg⟩ := P.exists_regular_splitWallTube hh hb hk h₀ B
  have hmem {z : Z} {t : ℝ} (hz : z ∈ Metric.ball (0 : Z) r) (ht : 0 < t) :
      P.splitWallChart (z,t) ∈ P.splitWallTube r := ⟨(z,t), ⟨hz,ht⟩, rfl⟩
  have hu : IsConnected (P.splitWallTube r) :=
    ⟨⟨_, hmem (Metric.mem_ball_self hr) zero_lt_one⟩, P.isPreconnected_splitWallTube r⟩
  let d := R.cartanSliceDenominator B C b
  have hnorm (x : h) := norm_cartanSliceDenominator B C hh h₀ hk x
  obtain ⟨c,_,he⟩ := R.cartanSliceDenominator_eq_const_mul B C b h₀ hh hu
    (y := id) (r := fun x => ‖d x‖) continuousOn_id (R.continuous_cartanSliceDenominator B C b hh).norm.continuousOn
    (fun x hx => by
      unfold d
      rw [hnorm]
      exact (Real.sqrt_pos.mpr (abs_pos.mpr (hreg x hx))).ne')
    (fun x _ => by unfold d; rw [hnorm, Real.sq_sqrt (abs_nonneg _)]; rfl)
  have heq (p : Z × ℝ) : D p = d (P.splitWallChart p) :=
    cartanChamberDenominator_eq_slice B C b hh _
  obtain ⟨hz,hd⟩ := P.splitWallDenominator_simple_zero B hh hα hb (C.rho X)
  have hc : rankOneWallPhase D = c := by
    apply phase_of_positive_ray (P.isRankOneRayDenominator_split hh h₀ B C b).1 hz hd
    intro t ht
    rw [heq]
    exact he _ (hmem (Metric.mem_ball_self hr) ht)
  filter_upwards [Metric.ball_mem_nhds (0 : Z) hr] with z hzr
  intro t ht
  rw [hc, heq]
  exact (he _ (hmem hzr ht)).trans (congrArg (fun u : ℝ => c * (u : ℂ)) (hnorm _))

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
