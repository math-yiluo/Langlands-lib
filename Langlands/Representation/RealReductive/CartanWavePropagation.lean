import Langlands.Analysis.LocalizedWaveEnergy
import Langlands.Analysis.ResolventWaveAverage
import Langlands.Analysis.SumOfSquaresGraphProduct
import Langlands.Representation.RealReductive.CartanWaveCutoffL2

/-! # Finite propagation in the Cartan radius -/

noncomputable section

open Filter Langlands.Analysis Langlands.Analysis.SumOfSquares MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)

local notation "H" => Lp ℂ 2 μ
private abbrev cutoffMul {ε : ℝ} (hε : 0 < ε) (r t : ℝ) :=
  boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoff hε r t)
local notation "N" => fun {ε : ℝ} (hε : 0 < ε) r t =>
  boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoffSlope hε r t)
private abbrev cutoffDerivativeMul {ε : ℝ} (hε : 0 < ε) (r t : ℝ)
    (i : B.SumOfSquaresIndex) :=
  boundedRealMulL2 (E := ℂ) μ (B.boundedWaveCutoffDerivative hε r t i)
local notation "M" => cutoffMul B μ
local notation "C" => cutoffDerivativeMul B μ

private def smoothingRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem smoothingRadius_pos (n : ℕ) : 0 < smoothingRadius n := by
  unfold smoothingRadius
  positivity

private theorem tendsto_smoothingRadius : Tendsto smoothingRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The closed submodule of `L²` functions vanishing almost everywhere off the Cartan tube
of nonnegative radius `r`. -/
def cartanTubeL2 (r : ℝ) : Submodule ℂ H :=
  ⨅ n, (M (smoothingRadius_pos n) (r + smoothingRadius n) 0).ker

theorem isClosed_cartanTubeL2 (r : ℝ) : IsClosed (B.cartanTubeL2 μ r : Set H) := by
  rw [cartanTubeL2, Submodule.coe_iInf]
  exact isClosed_iInter fun n => (M (smoothingRadius_pos n) (r + smoothingRadius n) 0).isClosed_ker

omit [OpensMeasurableSpace G] in
private theorem ae_zero_off_cartanTube_of_cutoffs {r t : ℝ} (hrt : 0 ≤ r + t) {u : H}
    (h : ∀ n : ℕ, ∀ᵐ g ∂μ,
      0 < B.boundedWaveCutoff (smoothingRadius_pos n) (r + smoothingRadius n) t g → u g = 0) :
    ∀ᵐ g ∂μ, g ∉ R.cartanTube B (r + t) → u g = 0 := by
  filter_upwards [ae_all_iff.2 h] with g hg hnot
  have hradius : r + t < B.cartanRadius g :=
    lt_of_not_ge (fun hle => hnot ((B.mem_cartanTube_iff_cartanRadius_le g hrt).2 hle))
  have hsmall : ∀ᶠ n in atTop, smoothingRadius n < B.cartanRadius g - (r + t) :=
    (tendsto_order.1 tendsto_smoothingRadius).2 _ (sub_pos.2 hradius)
  obtain ⟨n, hn⟩ := hsmall.exists
  apply hg n
  rw [boundedWaveCutoff_apply, waveCutoff]
  apply Real.smoothTransition.pos_of_pos
  linarith [B.cartanRadius_le_smoothedCartanRadius (smoothingRadius n) g]

theorem mem_cartanTubeL2_iff {r : ℝ} (hr : 0 ≤ r) {u : H} :
    u ∈ B.cartanTubeL2 μ r ↔ ∀ᵐ g ∂μ, g ∉ R.cartanTube B r → u g = 0 := by
  change u ∈ (⨅ n, (M (smoothingRadius_pos n) (r + smoothingRadius n) 0).ker) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · intro hu
    rw [← add_zero r]
    apply B.ae_zero_off_cartanTube_of_cutoffs μ (by simpa using hr)
    intro n
    have hzero : M (smoothingRadius_pos n) (r + smoothingRadius n) 0 u = 0 := hu n
    have hpos (g : G) : 0 ≤ B.boundedWaveCutoff (smoothingRadius_pos n)
        (r + smoothingRadius n) 0 g := B.waveCutoff_nonneg _ _ _ _
    apply (reApplyInnerSelf_boundedRealMulL2_eq_zero_iff μ _ hpos u).1
    simp only [ContinuousLinearMap.reApplyInnerSelf, hzero, inner_zero_left, map_zero]
  · intro hu n
    change M (smoothingRadius_pos n) (r + smoothingRadius n) 0 u = 0
    apply Lp.ext
    filter_upwards [hu, boundedRealMulL2_ae_eq μ
      (B.boundedWaveCutoff (smoothingRadius_pos n) (r + smoothingRadius n) 0) u,
      Lp.coeFn_zero ℂ 2 μ] with g hg hm hzero
    rw [hm, hzero, Pi.zero_apply]
    by_cases hmem : g ∈ R.cartanTube B r
    · rw [boundedWaveCutoff_apply, B.waveCutoff_zero_on_cartanTube
        (smoothingRadius_pos n).le hr hmem, zero_smul]
    · rw [hg hmem, smul_zero]

variable {D : Submodule ℂ (Lp ℂ 2 μ)} (X : B.SumOfSquaresIndex → D →ₗ[ℂ] D)
    (hD : Dense (D : Set (Lp ℂ 2 μ)))
    (hX : ∀ i (x y : D), ⟪(X i x : Lp ℂ 2 μ), (y : Lp ℂ 2 μ)⟫_ℂ =
      -⟪(x : Lp ℂ 2 μ), (X i y : Lp ℂ 2 μ)⟫_ℂ)
    (hM : ∀ {ε : ℝ} (hε : 0 < ε) r t (x : D), cutoffMul B μ hε r t (x : Lp ℂ 2 μ) ∈ D)
    (hprod : ∀ {ε : ℝ} (hε : 0 < ε) r t (x : D) i,
      (X i ⟨cutoffMul B μ hε r t (x : Lp ℂ 2 μ), hM hε r t x⟩ : Lp ℂ 2 μ) =
        cutoffMul B μ hε r t (X i x : Lp ℂ 2 μ) +
          cutoffDerivativeMul B μ hε r t i (x : Lp ℂ 2 μ))

local notation "J" => inclusion X
local notation "S" => resolvent X
local notation "hS" => resolvent_isPositive X
local notation "W" => ResolventWave.wave hS

include hD hX hM hprod

private theorem wave_ae_zero_on_positive_cutoff {r : ℝ} (hr : 0 ≤ r)
    (x : D) (hx : ∀ᵐ g ∂μ, g ∉ R.cartanTube B r → (x : H) g = 0)
    (hDx : ∀ i, ∀ᵐ g ∂μ, g ∉ R.cartanTube B r → (X i x : H) g = 0)
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ g ∂μ, 0 < B.boundedWaveCutoff hε (r + ε) t g → W b t (x : H) g = 0 := by
  obtain ⟨z, hz⟩ := exists_resolvent_pow_eq_domain X hX 3 x
  let m := M hε (r + ε)
  let n := N hε (r + ε)
  let c := C hε (r + ε)
  have hm (s : ℝ) : (m s).IsPositive :=
    isPositive_boundedRealMulL2 μ _ fun g => B.waveCutoff_nonneg ε (r + ε) s g
  have hn (s : ℝ) : (n s).IsPositive :=
    isPositive_boundedRealMulL2 μ _ fun g => B.waveCutoffSlope_nonneg ε (r + ε) s g
  have hw (s : ℝ) : ∃ w : energySpace X, J w = m s (J (waveVelocityLift X b s z)) ∧
      ∀ i, weakDerivative X i w = m s (weakDerivative X i (waveVelocityLift X b s z)) +
        c s i (J (waveVelocityLift X b s z)) :=
    ⟨weightedGraphVector X (m s) (c s) (hM hε _ s) (hprod hε _ s)
      (waveVelocityLift X b s z), rfl, fun _ => rfl⟩
  have hf (s : ℝ) :
      |2 * ∑ i, RCLike.re ⟪c s i (J (waveVelocityLift X b s z)),
        weakDerivative X i (waveLift X b s z)⟫_ℂ| ≤
      localizedEnergy X (n s) (waveLift X b s z) (waveVelocityLift X b s z) :=
    (B.abs_boundedRealMulL2_waveCutoffFlux_le μ hε (r + ε) s _ _).trans
      (le_add_of_nonneg_right ((hn s).2 _))
  have hinit (u : H) (hu : ∀ᵐ g ∂μ, g ∉ R.cartanTube B r → u g = 0) :
      (m 0).reApplyInnerSelf u = 0 := by
    apply (reApplyInnerSelf_boundedRealMulL2_eq_zero_iff μ _
      (fun g => B.waveCutoff_nonneg ε (r + ε) 0 g) u).2
    filter_upwards [hu] with g hg hpos
    exact hg (fun hg' => hpos.ne' (B.waveCutoff_zero_on_cartanTube hε.le hr hg'))
  have he₀ : localizedEnergy X (m 0) (waveLift X b 0 z) (waveVelocityLift X b 0 z) = 0 := by
    have hv : J (waveVelocityLift X b 0 z) = 0 := by
      simp [waveVelocityLift, ResolventWave.velocity_zero]
    have hzero : (m 0).reApplyInnerSelf 0 = 0 := by
      simp [ContinuousLinearMap.reApplyInnerSelf]
    have hderiv (i : B.SumOfSquaresIndex) : (m 0).reApplyInnerSelf (X i x : H) = 0 :=
      hinit _ (hDx i)
    simp only [localizedEnergy, hv, waveLift_zero_eq_fromDomain X hD hX b hz,
      inclusion_fromDomain, weakDerivative_fromDomain, hinit _ hx, hderiv, hzero,
      Finset.sum_const_zero, add_zero]
  have he := localizedEnergy_eq_zero X b z m n c
    (fun s _ => B.hasDerivAt_boundedRealMulL2_waveCutoff μ hε (r + ε) s)
    (fun s _ => hm s) (fun s _ => hw s) (fun s _ => hf s) he₀ ht
  have hdis : (m t).reApplyInnerSelf (J (waveLift X b t z)) = 0 := by
    apply le_antisymm _ ((hm t).2 _)
    refine le_trans (le_add_of_nonneg_left ?_) he.le
    exact add_nonneg ((hm t).2 _) (Finset.sum_nonneg fun _ _ => (hm t).2 _)
  rw [inclusion_waveLift X hD, hz] at hdis
  exact (reApplyInnerSelf_boundedRealMulL2_eq_zero_iff μ _
    (fun g => B.waveCutoff_nonneg ε (r + ε) t g) _).1 hdis

/-- The sum-of-squares wave travels at speed at most one in the Cartan radius. -/
theorem wave_mem_cartanTubeL2 {r : ℝ} (hr : 0 ≤ r) (x : D)
    (hx : (x : H) ∈ B.cartanTubeL2 μ r)
    (hDx : ∀ i, (X i x : H) ∈ B.cartanTubeL2 μ r) (b t : ℝ) :
    W b t (x : H) ∈ B.cartanTubeL2 μ (r + |t|) := by
  have he : W b t = W b |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, ResolventWave.wave_neg]
  rw [he, B.mem_cartanTubeL2_iff μ (add_nonneg hr (abs_nonneg t))]
  exact B.ae_zero_off_cartanTube_of_cutoffs μ (add_nonneg hr (abs_nonneg t)) fun n =>
    B.wave_ae_zero_on_positive_cutoff μ X hD hX hM hprod hr x
      ((B.mem_cartanTubeL2_iff μ hr).1 hx) (fun i => (B.mem_cartanTubeL2_iff μ hr).1 (hDx i))
      b (smoothingRadius_pos n) (abs_nonneg t)

/-- Averaging the wave over times of absolute value at most `T` enlarges the
Cartan radius of the initial support by at most `T`. -/
theorem average_mem_cartanTubeL2 {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (x : D)
    (hx : (x : H) ∈ B.cartanTubeL2 μ r)
    (hDx : ∀ i, (X i x : H) ∈ B.cartanTubeL2 μ r) (b : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hfs : ∀ t, f t ≠ 0 → |t| ≤ T) :
    ResolventWave.average hS (denseRange_resolvent X hD) b f hf hc (x : H) ∈
      B.cartanTubeL2 μ (r + T) := by
  rw [cartanTubeL2, Submodule.mem_iInf]
  intro n
  let m := M (smoothingRadius_pos n) (r + T + smoothingRadius n) 0
  change m (ResolventWave.average hS (denseRange_resolvent X hD) b f hf hc (x : H)) = 0
  have hwc := ResolventWave.continuous_wave_apply hS (denseRange_resolvent X hD) b (x : H)
  have hi : Integrable (fun t => f t • W b t (x : H)) :=
    (hf.smul hwc).integrable_of_hasCompactSupport hc.smul_right
  rw [ResolventWave.average_apply]
  have hm (t : ℝ) : m (f t • W b t (x : H)) = 0 := by
    by_cases hft : f t = 0
    · rw [hft, zero_smul, map_zero]
    have hw := B.wave_mem_cartanTubeL2 μ X hD hX hM hprod hr x hx hDx b t
    have hw' : W b t (x : H) ∈ B.cartanTubeL2 μ (r + T) := by
      rw [B.mem_cartanTubeL2_iff μ (add_nonneg hr hT)]
      filter_upwards [(B.mem_cartanTubeL2_iff μ (add_nonneg hr (abs_nonneg t))).1 hw]
        with g hgz hg
      apply hgz
      rw [B.mem_cartanTube_iff_cartanRadius_le g (add_nonneg hr (abs_nonneg t))]
      intro hgr
      apply hg
      exact (B.mem_cartanTube_iff_cartanRadius_le g (add_nonneg hr hT)).2
        (hgr.trans (add_le_add_right (hfs t hft) r))
    rw [cartanTubeL2, Submodule.mem_iInf] at hw'
    have hker : m (W b t (x : H)) = 0 := hw' n
    rw [map_smul, hker, smul_zero]
  calc
    _ = ∫ t : ℝ, m (f t • W b t (x : H)) := (m.integral_comp_comm hi).symm
    _ = 0 := by simp_rw [hm, integral_zero]

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
