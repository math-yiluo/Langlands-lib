import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The rank-one orbital limits for tests that depend on a converging parameter. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ

private theorem signed_eq {t : ℝ} (ht : 0 < t) {f : V → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-t)) f -
      rankOneNormalizedOrbitIntegral 1 (0, (t : ℂ)) f =
    (2 * π) • ((2 * π * t)⁻¹ • ((∫ p, f p ∂rankOneFiberMeasure (-1) (t ^ 2)) -
      ∫ p, f p ∂rankOneFiberMeasure (-1) (-(t ^ 2)))) := by
  rw [rankOneNormalizedOrbitIntegral_elliptic_pair ht hf hfc,
    rankOneNormalizedOrbitIntegral_split ht, ← smul_sub, smul_smul]
  congr 1
  field_simp

private theorem definite_eq {t : ℝ} (ht : 0 < t) (f : V → ℂ) :
    rankOneNormalizedOrbitIntegral 2 (0, (t : ℂ)) f =
      (2 * π) • ((2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2))) := by
  rw [rankOneNormalizedOrbitIntegral_definite ht, smul_smul]
  congr 1
  field_simp

private theorem exists_small {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ c * η < ε := by
  have h1 : 0 < c + 1 := by linarith
  refine ⟨Real.toNNReal (ε / (2 * (c + 1))), Real.toNNReal_pos.mpr (by positivity), ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg hc hε.le]

/-- If tests with a common axial support converge to a Lipschitz test, with the supremum and the
Lipschitz constant of the difference tending to zero, then the rank-one orbital limits hold
jointly along any parameter tending to zero from above. -/
theorem tendsto_rankOneOrbitalLimit_family {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hτ : Tendsto τ l (𝓝[>] 0)) {f : ι → V → ℂ} {f₀ : V → ℂ} {L : ℝ≥0}
    (hf₀ : LipschitzWith L f₀) (hf₀c : HasCompactSupport f₀)
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i (p : V), p.1 ∉ Icc (-R) R → f i p = 0)
    (hR₀ : ∀ p : V, p.1 ∉ Icc (-R) R → f₀ p = 0)
    (hsmall : ∀ η : ℝ≥0, 0 < η → ∀ᶠ i in l,
      LipschitzWith η (fun p => f i p - f₀ p) ∧ ∀ p, ‖f i p - f₀ p‖ ≤ η) :
    Tendsto (fun i => rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (τ i)) (f i) +
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-τ i)) (f i) -
      rankOneNormalizedOrbitIntegral 1 (0, (τ i : ℂ)) (f i))
      l (𝓝 (-(2 * π : ℝ) • f₀ (0, 0))) ∧
    Tendsto (fun i => rankOneNormalizedOrbitIntegral 2 (0, (τ i : ℂ)) (f i))
      l (𝓝 ((2 * π : ℝ) • f₀ (0, 0))) := by
  obtain ⟨hlim, hdef⟩ := harrisShelstadRankOneOrbitalLimit f₀ L hf₀ hf₀c
  have hpos : ∀ᶠ i in l, 0 < τ i := hτ (self_mem_nhdsWithin)
  have hπ : 0 < 2 * π := by positivity
  have hint (g : V → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) (ε s : ℝ) :
      Integrable g (rankOneFiberMeasure ε s) :=
    hg.integrable_of_hasCompactSupport hgc
  have hdiff (η : ℝ≥0) (hη : 0 < η) : ∀ᶠ i in l,
      ‖(rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (τ i)) (f i) +
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-τ i)) (f i) -
        rankOneNormalizedOrbitIntegral 1 (0, (τ i : ℂ)) (f i)) -
      (rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (τ i)) f₀ +
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-τ i)) f₀ -
        rankOneNormalizedOrbitIntegral 1 (0, (τ i : ℂ)) f₀)‖ ≤ 2 * π * (2 * R + 1) * η ∧
      ‖rankOneNormalizedOrbitIntegral 2 (0, (τ i : ℂ)) (f i) -
        rankOneNormalizedOrbitIntegral 2 (0, (τ i : ℂ)) f₀‖ ≤ 2 * π * η := by
    filter_upwards [hsmall η hη, hpos] with i hi ht
    obtain ⟨hLip, hsup⟩ := hi
    have hgR (p : V) (hp : p.1 ∉ Icc (-R) R) : f i p - f₀ p = 0 := by
      rw [hR i p hp, hR₀ p hp, sub_zero]
    have hA := integral_sub (hint _ (hf i) (hfc i) (-1) (τ i ^ 2))
      (hint _ hf₀.continuous hf₀c (-1) (τ i ^ 2))
    have hB := integral_sub (hint _ (hf i) (hfc i) (-1) (-(τ i ^ 2)))
      (hint _ hf₀.continuous hf₀c (-1) (-(τ i ^ 2)))
    have hC := integral_sub (hint _ (hf i) (hfc i) 1 (τ i ^ 2))
      (hint _ hf₀.continuous hf₀c 1 (τ i ^ 2))
    constructor
    · rw [signed_eq ht (hf i) (hfc i), signed_eq ht hf₀.continuous hf₀c, ← smul_sub, ← smul_sub]
      have hkey : ((∫ p, f i p ∂rankOneFiberMeasure (-1) (τ i ^ 2)) -
            ∫ p, f i p ∂rankOneFiberMeasure (-1) (-(τ i ^ 2))) -
          ((∫ p, f₀ p ∂rankOneFiberMeasure (-1) (τ i ^ 2)) -
            ∫ p, f₀ p ∂rankOneFiberMeasure (-1) (-(τ i ^ 2))) =
          (∫ p, f i p - f₀ p ∂rankOneFiberMeasure (-1) (τ i ^ 2)) -
            ∫ p, f i p - f₀ p ∂rankOneFiberMeasure (-1) (-(τ i ^ 2)) := by
        rw [hA, hB]
        abel
      rw [hkey, norm_smul, Real.norm_of_nonneg hπ.le]
      calc 2 * π * ‖(2 * π * τ i)⁻¹ • ((∫ p, f i p - f₀ p ∂rankOneFiberMeasure (-1) (τ i ^ 2)) -
            ∫ p, f i p - f₀ p ∂rankOneFiberMeasure (-1) (-(τ i ^ 2)))‖ ≤
            2 * π * (2 * R * η + η) :=
            mul_le_mul_of_nonneg_left (norm_rankOneFiberDifference_le hLip hR0 hgR hsup ht) hπ.le
        _ = 2 * π * (2 * R + 1) * η := by ring
    · rw [definite_eq ht, definite_eq ht, ← smul_sub, ← smul_sub, ← hC, norm_smul,
        Real.norm_of_nonneg hπ.le]
      exact mul_le_mul_of_nonneg_left (norm_rankOneFiberDefinite_le hsup ht) hπ.le
  have hsmallLimit (c : ℝ) (hc : 0 ≤ c) (X Y : ι → ℂ)
      (hXY : ∀ η : ℝ≥0, 0 < η → ∀ᶠ i in l, ‖X i - Y i‖ ≤ c * η) :
      Tendsto (fun i => X i - Y i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := exists_small hc hε
    filter_upwards [hXY η hη] with i hi
    rw [dist_zero_right]
    exact hi.trans_lt hηε
  have hc : 0 ≤ 2 * π * (2 * R + 1) := mul_nonneg hπ.le (by linarith)
  constructor
  · have h := (hlim.comp hτ).add (hsmallLimit _ hc _ _ fun η hη => (hdiff η hη).mono fun i hi => hi.1)
    rw [add_zero] at h
    exact h.congr fun i => add_sub_cancel _ _
  · have h := (hdef.comp hτ).add (hsmallLimit _ hπ.le _ _ fun η hη => (hdiff η hη).mono fun i hi => hi.2)
    rw [add_zero] at h
    exact h.congr fun i => add_sub_cancel _ _

/-- The rank-one orbital limits for a continuously differentiable compactly supported test that
also depends on a parameter `y`, taken jointly as `t` tends to zero from above and `y` tends
to `y₀`. -/
theorem tendsto_rankOneOrbitalLimit_contDiff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {G : V × Y → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (y₀ : Y) :
    Tendsto (fun q : ℝ × Y =>
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative q.1) (fun p => G (p, q.2)) +
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-q.1))
          (fun p => G (p, q.2)) -
        rankOneNormalizedOrbitIntegral 1 (0, (q.1 : ℂ)) (fun p => G (p, q.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 (-(2 * π : ℝ) • G ((0, 0), y₀))) ∧
    Tendsto (fun q : ℝ × Y => rankOneNormalizedOrbitIntegral 2 (0, (q.1 : ℂ)) (fun p => G (p, q.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 ((2 * π : ℝ) • G ((0, 0), y₀))) := by
  have hslice (y : Y) : ContDiff ℝ 1 (fun p : V => G (p, y)) :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hK : IsCompact (Prod.fst '' tsupport G) := hGc.isCompact.image continuous_fst
  have hsupp (y : Y) : HasCompactSupport (fun p : V => G (p, y)) :=
    HasCompactSupport.intro hK fun p hp =>
      image_eq_zero_of_notMem_tsupport fun h => hp ⟨(p, y), h, rfl⟩
  obtain ⟨L, hL⟩ := (hslice y₀).lipschitzWith_of_hasCompactSupport (hsupp y₀) one_ne_zero
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_fst.norm.continuousOn
  have hR (y : Y) (p : V) (hp : p.1 ∉ Icc (-max B 0) (max B 0)) : G (p, y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hp
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using
      (hB ⟨p, ⟨(p, y), h, rfl⟩, rfl⟩).trans (le_max_left B 0))
  have huG := hGc.uniformContinuous_of_continuous hG.continuous
  have huD := (hGc.fderiv ℝ).uniformContinuous_of_continuous (hG.continuous_fderiv one_ne_zero)
  have hsmall : ∀ η : ℝ≥0, 0 < η → ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 y₀,
      LipschitzWith η (fun p : V => G (p, q.2) - G (p, y₀)) ∧
        ∀ p : V, ‖G (p, q.2) - G (p, y₀)‖ ≤ η := by
    intro η hη
    have hη' : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuous_iff.mp huG η hη'
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.mp huD η hη'
    filter_upwards [tendsto_snd.eventually (Metric.ball_mem_nhds y₀ (lt_min hδ₁ hδ₂))] with q hq
    have hd (p : V) : dist (p, q.2) (p, y₀) < min δ₁ δ₂ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (lt_min hδ₁ hδ₂) hq
    have hd1 (p : V) (y : Y) : HasFDerivAt (fun p : V => G (p, y))
        ((fderiv ℝ G (p, y)).comp (ContinuousLinearMap.inl ℝ V Y)) p :=
      ((hG.differentiable one_ne_zero) (p, y)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p y)
    constructor
    · refine lipschitzOnWith_univ.mp (convex_univ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (f' := fun p => (fderiv ℝ G (p, q.2)).comp (ContinuousLinearMap.inl ℝ V Y) -
          (fderiv ℝ G (p, y₀)).comp (ContinuousLinearMap.inl ℝ V Y))
        (fun p _ => ((hd1 p q.2).sub (hd1 p y₀)).hasFDerivWithinAt) (fun p _ => ?_))
      have h := (h₂ ((hd p).trans_le (min_le_right _ _))).le
      rw [dist_eq_norm] at h
      rw [← NNReal.coe_le_coe, coe_nnnorm, ← ContinuousLinearMap.sub_comp]
      calc ‖(fderiv ℝ G (p, q.2) - fderiv ℝ G (p, y₀)).comp (ContinuousLinearMap.inl ℝ V Y)‖ ≤
            ‖fderiv ℝ G (p, q.2) - fderiv ℝ G (p, y₀)‖ * ‖ContinuousLinearMap.inl ℝ V Y‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ G (p, q.2) - fderiv ℝ G (p, y₀)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ V Y) (norm_nonneg _)
        _ ≤ η := by rwa [mul_one]
    · intro p
      have h := (h₁ ((hd p).trans_le (min_le_left _ _))).le
      rwa [dist_eq_norm] at h
  exact tendsto_rankOneOrbitalLimit_family tendsto_fst hL (hsupp y₀)
    (fun q => (hslice q.2).continuous) (fun q => hsupp q.2) (le_max_right B 0)
    (fun q => hR q.2) (hR y₀) hsmall

universe u

/-- For a continuously differentiable compactly supported test on `(ℝ × ℂ) × Y`, the
trace-normalized elliptic-minus-split sum of its slices tends to `-2π` times its value at the
origin of the slice through `y₀`, and the definite integral tends to `2π` times that value, jointly
as `t → 0⁺` and `y → y₀`. -/
def HarrisShelstadRankOneFamilyLimitStatement : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : V × Y → ℂ),
    ContDiff ℝ 1 G → HasCompactSupport G → ∀ y₀ : Y,
    Tendsto (fun q : ℝ × Y =>
      rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative q.1) (fun p => G (p, q.2)) +
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative (-q.1))
          (fun p => G (p, q.2)) -
        rankOneNormalizedOrbitIntegral 1 (0, (q.1 : ℂ)) (fun p => G (p, q.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 (-(2 * π : ℝ) • G ((0, 0), y₀))) ∧
    Tendsto (fun q : ℝ × Y => rankOneNormalizedOrbitIntegral 2 (0, (q.1 : ℂ)) (fun p => G (p, q.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 ((2 * π : ℝ) • G ((0, 0), y₀)))

theorem harrisShelstadRankOneFamilyLimit : HarrisShelstadRankOneFamilyLimitStatement.{u} :=
  fun _ _ _ _ hG hGc y₀ => tendsto_rankOneOrbitalLimit_contDiff hG hGc y₀

end Langlands.Shimura.KottwitzReal
