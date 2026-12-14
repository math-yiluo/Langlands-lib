import Langlands.Representation.RealReductive.CartanWallRegularChart
import Langlands.Representation.RealReductive.CartanSliceDenominatorSquare
import Langlands.Representation.RealReductive.CartanExponentialGermBound
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
open Filter _root_.Topology
local notation "H" => R.cartanSliceSubalgebra 𝔱
variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀) (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))
  {J : Type*} [Fintype J] (b : R.cartanSubgroup 𝔱) (θ : G → ℂ) (Λ : J → (R.cartanSliceSubalgebra 𝔱) →ₗ[ℂ] ℂ)
local notation "L" => (fun i => R.cartanSliceRestrictForm 𝔱 (Λ i))

/-- Coefficients in coordinates based at the wall after continuing an
expansion given in coordinates based at the regular displacement `x`. -/
def cartanRebase (ρ : H →ₗ[ℂ] ℂ) (x : 𝔱) (c : J → ℂ) (i : J) : ℂ :=
  Complex.exp (R.cartanSliceRestrictForm 𝔱 ρ x) * c i /
    Complex.exp (R.cartanSliceRestrictForm 𝔱 (Λ i) x)

/-- A numerator germ expressed in exponential coordinates from a fixed,
possibly singular, Cartan element. -/
def HasBasedCartanExpansion (x : 𝔱) (c : J → ℂ) : Prop :=
  (fun y => R.cartanSliceDenominator B C b y * θ ((b : G) * R.cartanSlice 𝔱 y)) =ᶠ[𝓝 x]
    schmidCartanWallExpansion L c

variable {R B C b θ Λ}

theorem HasCartanSliceNumerator.based (ht : R.IsCartanSubalgebra 𝔱)
    {x : 𝔱} {c : J → ℂ}
    (h : R.HasCartanSliceNumerator B (C.rho X₀) ((b : G) * R.cartanSlice 𝔱 x) θ Λ c) :
    R.HasBasedCartanExpansion B C b θ Λ x (R.cartanRebase Λ (C.rho X₀) x c) := by
  have htend : Tendsto (fun z : 𝔱 => z - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun z : 𝔱 => z - x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  unfold HasCartanSliceNumerator at h
  unfold HasBasedCartanExpansion
  filter_upwards [htend.eventually h] with z hz
  generalize he : z - x = t at hz
  have he' : z = x + t := by rw [← he, add_sub_cancel]
  rw [he', cartanSliceDenominator, map_add, Complex.exp_add, R.cartanSlice_add 𝔱 ht,
    ← mul_assoc (b : G), mul_assoc (Complex.exp _) (Complex.exp _), mul_assoc (Complex.exp _),
    hz, Finset.mul_sum, schmidCartanWallExpansion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cartanRebase, map_add, Complex.exp_add, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem HasBasedCartanExpansion.continueOn (ht : R.IsCartanSubalgebra 𝔱)
    (hloc : ∀ z : 𝔱, R.IsRegular ((b : G) * R.cartanSlice 𝔱 z) →
      ∃ c, R.HasCartanSliceNumerator B (C.rho X₀) ((b : G) * R.cartanSlice 𝔱 z) θ Λ c)
    {S : Set 𝔱} (hs : IsPreconnected S)
    (hr : ∀ z ∈ S, R.IsRegular ((b : G) * R.cartanSlice 𝔱 z))
    {x y : 𝔱} (hx : x ∈ S) (hy : y ∈ S) {c : J → ℂ}
    (hg : R.HasBasedCartanExpansion B C b θ Λ x c) : R.HasBasedCartanExpansion B C b θ Λ y c := by
  let f (z : 𝔱) := R.cartanSliceDenominator B C b z * θ ((b : G) * R.cartanSlice 𝔱 z)
  have he : ∀ z ∈ S, ∃ d, f =ᶠ[𝓝 z] schmidCartanWallExpansion L d := by
    intro z hz
    obtain ⟨d,hd⟩ := hloc z (hr z hz)
    exact ⟨_, hd.based (b := b) ht⟩
  obtain ⟨d,hd⟩ := he y hy
  have hc := cartanGroupedCoefficient_eq_of_preconnected L f hs he hx hy hg hd
  apply hd.trans
  exact Eventually.of_forall fun z => by
    rw [schmidCartanWallExpansion_grouped L d, schmidCartanWallExpansion_grouped L c, hc]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {j : Z →ₗ[ℝ] 𝔱} {N : 𝔱}

/-- A single germ at any sufficiently small positive value of the normal
parameter determines the expansion throughout the positive half-chart. -/
theorem IsCartanWallChart.continue_positive (hw : R.IsCartanWallChart b j N)
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hloc : ∀ z : 𝔱, R.IsRegular ((b : G) * R.cartanSlice 𝔱 z) →
      ∃ c, R.HasCartanSliceNumerator B (C.rho X₀) ((b : G) * R.cartanSlice 𝔱 z) θ Λ c) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), R.IsRegular ((b : G) * R.cartanSlice 𝔱 (s • N)) ∧
      ∀ c, R.HasBasedCartanExpansion B C b θ Λ (s • N) c →
        ∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
          R.cartanSliceDenominator B C b (j p.1 + p.2 • N) *
            θ ((b : G) * R.cartanSlice 𝔱 (j p.1 + p.2 • N)) =
          schmidCartanWallExpansion L c (j p.1 + p.2 • N) := by
  let y (p : Z × ℝ) := j p.1 + p.2 • N
  have hy : Continuous y := (j.continuous_of_finiteDimensional.comp continuous_fst).add
    (continuous_snd.smul continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hw.regular h₀ ht)
  let U := Metric.ball (0 : Z × ℝ) r ∩ {p | 0 < p.2}
  have hu : Convex ℝ U := (convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Z ℝ).isLinear 0)
  have hc : IsPreconnected (y '' U) := hu.isPreconnected.image y hy.continuousOn
  have hreg : ∀ z ∈ y '' U, R.IsRegular ((b : G) * R.cartanSlice 𝔱 z) := by
    rintro z ⟨p,hp,rfl⟩
    exact hball hp.1 (ne_of_gt hp.2)
  have he : Tendsto (fun s : ℝ => ((0 : Z), s)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto
  filter_upwards [he.eventually (Metric.ball_mem_nhds _ hr), self_mem_nhdsWithin] with s hs hp
  have hx : s • N ∈ y '' U := ⟨(0,s), ⟨hs,hp⟩, by simp [y]⟩
  refine ⟨hreg _ hx, fun c hg => ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z × ℝ) hr] with p hp ht'
  have hm : y p ∈ y '' U := ⟨p,⟨hp,ht'⟩,rfl⟩
  have hb := hg.continueOn ht.1 hloc hc hreg hx hm
  exact Filter.EventuallyEq.eq_of_nhds hb

end Langlands.RealReductive.RealReductiveGroup
