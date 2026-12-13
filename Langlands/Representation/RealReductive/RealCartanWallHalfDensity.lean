import Langlands.Representation.RealReductive.RealCartanRankOneDiscriminant
import Langlands.Representation.RealReductive.RealCartanRankOneRegular
import Langlands.Representation.RealReductive.RealCartanRankOneSliceClass
import Langlands.Representation.RealReductive.CartanSliceDenominatorSquare
import Langlands.Representation.RealReductive.CartanConjugationSections

/-! # Half-density and the Weyl denominator on an open side of a real wall -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
local notation "Z" => rankOneRootKernel α
local notation "A(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "V" => (Fin 3 → ℝ)
local notation "b₀" => ((b : R.zeroGroup) : G)
local notation "K" => LieSubalgebra.toSubmodule (Fixed(b₀))

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Filter Set MeasureTheory
open scoped _root_.Topology


/-- The factor left by the chart normalization when dividing by the linear
normal coordinate of the rank-one discriminant. -/
def rankOneWallScale (ha : IsSplit(b₀)) (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) : ℝ :=
  Real.sqrt |(L.symm.toContinuousLinearMap.comp
    (fixedExponentialSliceBlockEquiv I b₀ ha).toContinuousLinearMap).det| / 2

theorem rankOneWallScale_pos (ha : IsSplit(b₀)) (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) :
    0 < rankOneWallScale (b := b) ha L := by
  have hn := ((fixedExponentialSliceBlockEquiv I b₀ ha).trans L.symm).toLinearEquiv.isUnit_det'.ne_zero
  exact div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hn)) (by norm_num)

private theorem sqrt_factor {d w σ t : ℝ} (hd : 0 ≤ d) (ht : 0 < t)
    (he : d * |w| = σ * (4 * t ^ 2)) :
    t * Real.sqrt σ = (Real.sqrt d / 2) * Real.sqrt |w| := by
  have hσ : 0 ≤ σ := nonneg_of_mul_nonneg_left (he ▸ mul_nonneg hd (abs_nonneg w)) (by positivity : 0 < 4 * t ^ 2)
  have he' := congrArg Real.sqrt he
  rw [Real.sqrt_mul hd, Real.sqrt_mul hσ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_sq ht.le, show Real.sqrt 4 = 2 by norm_num] at he'
  linarith

variable [T2Space G]

set_option maxHeartbeats 1300000 in
theorem smul_weightedSliceValue_eq_weyl (hc : HC) (ha : IsSplit(b₀))
    (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) (θ : G → ℂ) (z : Z) (x : V)
    {t : ℝ} (ht : 0 < t) (hx : |x 0 * x 1 + x 2 ^ 2| = t ^ 2) :
    t • weightedSliceValue (R := R) b₀ L θ (A(hc, ha) (z,x)) =
      let g := b₀ * R.exp (P.rankOneWallVector z x)
      ((rankOneWallScale (b := b) ha L : ℝ) : ℂ) * (Real.sqrt |R.weylDiscriminant g| * θ g) := by
  have hn := abs_pos.mp (hx.symm ▸ sq_pos_of_pos ht : 0 < |x 0*x 1+x 2^2|)
  have he := P.abs_weylDiscriminant_rankOneWall hh hα hb hc ha L z x hn
  rw [hx] at he
  have hs : t * fixedExponentialSliceHalfDensity I b₀ L (A(hc, ha) (z,x)) =
      rankOneWallScale (b := b) ha L * Real.sqrt |R.weylDiscriminant (b₀ * R.exp (P.rankOneWallVector z x))| :=
    sqrt_factor (abs_nonneg _) ht he
  rw [weightedSliceValue_eq_exp, smul_smul, hs, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rfl

private theorem connected_half_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (0 : E × ℝ) r ∩ {p | 0 < p.2}) := by
  refine ⟨⟨(0,r/2), ?_, by dsimp; positivity⟩,
    ((convex_ball (0 : E × ℝ) r).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ E ℝ).isLinear (0 : ℝ))).isPreconnected⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r/2)]
  exact max_lt hr (by linarith)

variable [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {X₀ : R.cartanSliceSubalgebra 𝔱}

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- On a Cartan side parametrized by a positive normal variable `t`, the
weighted value multiplied by `t` is a constant multiple of the numerator. -/
theorem eventually_weightedSliceValue_eq_numerator (hc : HC) (ha : IsSplit(b₀))
    (μ : Measure G) [μ.IsHaarMeasure] (h₀ : R.zeroGroup = ⊤)
    (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) (θ : G → ℂ)
    (ht : R.IsThetaStableCartan 𝔱) (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)
    (C : WeightBasis (R.cartanSliceSubalgebra 𝔱)) (b' : R.cartanSubgroup 𝔱)
    (y : Z × ℝ → 𝔱) (hy : Continuous y) (x : ℝ → V) (hx : Continuous x) (hx₀ : x 0 = 0)
    (hq : ∀ t, |x t 0 * x t 1 + (x t 2)^2| = t^2)
    (hg : ∀ p : Z × ℝ, b₀ * R.exp (P.rankOneWallVector p.1 (x p.2)) =
      ((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 (y p)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
      p.2 • weightedSliceValue (R := R) b₀ L θ (A(hc, ha) (p.1,x p.2)) =
        c * (R.cartanSliceDenominator B C b' (y p) * θ (((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 (y p))) := by
  let g (p : Z × ℝ) := ((b' : R.zeroGroup) : G) * R.cartanSlice 𝔱 (y p)
  let σ (p : Z × ℝ) := Real.sqrt |R.weylDiscriminant (g p)|
  have hg' : Continuous g := continuous_const.mul (R.continuous_exp.comp
    (continuous_subtype_val.comp hy))
  have hσ : Continuous σ := (R.continuous_weylDiscriminant.comp hg').abs.sqrt
  let A₀ : (Z × V) ≃L[ℝ] K := A(hc, ha)
  have hlim : Tendsto (fun p : Z × ℝ => A(hc, ha) (p.1,x p.2)) (𝓝 0) (𝓝 0) := by
    have hl : Tendsto (fun p : Z × ℝ => (p.1, x p.2)) (𝓝 0) (𝓝 0) := by
      simpa [hx₀, Prod.mk_zero_zero] using
        (continuous_fst.prodMk (hx.comp continuous_snd) : Continuous (fun p : Z × ℝ => (p.1, x p.2))).tendsto 0
    have he := A₀.continuous.tendsto 0
    rw [map_zero] at he
    exact he.comp hl
  have hreg : ∀ᶠ p : Z × ℝ in 𝓝 0, 0 < p.2 → R.IsRegular (g p) := by
    filter_upwards [hlim.eventually (P.eventually_regular_rankOneExponentialSlice hh hα hb hc μ ha)] with p hp ht'
    dsimp only at hp
    rw [ContinuousLinearEquiv.symm_apply_apply] at hp
    have hn : x p.2 0 * x p.2 1 + (x p.2 2)^2 ≠ 0 := abs_pos.mp (by rw [hq]; positivity)
    have he : translatedCentralizerExponential I b₀ (A(hc, ha) (p.1,x p.2)) = g p :=
      (congrArg (b₀ * ·) (R.boundarylessExponential_eq_exp (P.rankOneWallVector p.1 (x p.2)))).trans (hg p)
    change g p ∈ R.regularSet
    rw [R.regularSet_eq_harishChandraRegular, ← he]
    exact hp hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hreg
  obtain ⟨d, hd, he⟩ := R.cartanSliceDenominator_eq_const_mul B C b' h₀ ht
    (connected_half_ball (E := Z) hr) hy.continuousOn hσ.continuousOn
    (fun p hp => (Real.sqrt_pos.mpr (abs_pos.mpr (hball hp.1 hp.2))).ne')
    (fun p _ => (Real.sq_sqrt (abs_nonneg (R.weylDiscriminant (g p)))).symm)
  refine ⟨(rankOneWallScale (b := b) ha L : ℂ) / d, div_ne_zero
    (Complex.ofReal_ne_zero.mpr (rankOneWallScale_pos (b := b) ha L).ne') hd, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z × ℝ) hr] with p hp ht'
  have hv := P.smul_weightedSliceValue_eq_weyl hh hα hb hc ha L θ p.1 (x p.2) ht' (hq p.2)
  dsimp only at hv
  rw [hg] at hv
  rw [hv, he p ⟨hp, ht'⟩, mul_assoc d, ← mul_assoc (_ / d), div_mul_cancel₀ _ hd]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
