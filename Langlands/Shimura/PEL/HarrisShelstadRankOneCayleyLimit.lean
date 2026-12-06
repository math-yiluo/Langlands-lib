import Langlands.Shimura.PEL.HarrisShelstadRankOneCayley
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Transfer of the rank-one limit to group orbit integrals in Cayley coordinates. -/

noncomputable section

open Filter Langlands.QuotientIntegration MeasureTheory Metric Set
open scoped ContDiff ENNReal Matrix.Norms.Operator Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation:max "q" r:max p:max => rankOneQuadraticForm (rankOneSignatureSign r) p

private def cayleyCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cayleyTest (r : ℕ) (f : Mat → ℂ) (p : V) : ℂ :=
  cayleyCutoff (q r p) • f (rankOneCayleyMatrix r p)

private theorem cayleyCutoff_eq_one {s : ℝ} (hs : |s| ≤ 1 / 4) : cayleyCutoff s = 1 :=
  cayleyCutoff.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq, cayleyCutoff] using hs)

private theorem cayleyCutoff_zero {s : ℝ} (hs : 1 / 2 ≤ |s|) : cayleyCutoff s = 0 :=
  cayleyCutoff.zero_of_le_dist (by simpa [Real.dist_eq, cayleyCutoff] using hs)

private theorem contDiff_rankOneQuadraticForm (ε : ℝ) :
    ContDiff ℝ ∞ (rankOneQuadraticForm ε) := by
  have hre : ContDiff ℝ ∞ (fun p : V => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : V => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  unfold rankOneQuadraticForm
  simp only [Complex.normSq_apply]
  fun_prop

private theorem contDiffAt_rankOneCayleyMatrix (r : ℕ) {p : V} (hp : q r p ≠ -1) :
    ContDiffAt ℝ ∞ (rankOneCayleyMatrix r) p := by
  let s := rankOneQuadraticForm (rankOneSignatureSign r)
  have hs : ContDiffAt ℝ ∞ s p := (contDiff_rankOneQuadraticForm _).contDiffAt
  have hden : 1 + s p ≠ 0 := fun h => hp (by linarith)
  have ha := (contDiffAt_const (c := (1 : ℝ))).sub hs |>.div (contDiffAt_const.add hs) hden
  have hb := (contDiffAt_const (c := (2 : ℝ))).div (contDiffAt_const.add hs) hden
  have hY : ContDiff ℝ ∞ (fun p : V => rankOneLieMatrix r (0, p)) :=
    (rankOneLieMatrix r).toContinuousLinearMap.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact (ha.smul contDiffAt_const).add (hb.smul hY.contDiffAt)

private theorem contDiff_cayleyTest (r : ℕ) {f : Mat → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cayleyTest r f) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hp : q r p = -1
  · have hn : ∀ᶠ z in 𝓝 p, q r z < -(1 / 2) :=
      (continuous_rankOneQuadraticForm _).continuousAt.eventually (gt_mem_nhds (by rw [hp]; norm_num))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    have hb : (1 / 2 : ℝ) ≤ |q r z| := by rw [abs_of_neg (by linarith)]; linarith
    simp only [cayleyTest, cayleyCutoff_zero hb, zero_smul]
  · exact (cayleyCutoff.contDiff.comp (contDiff_rankOneQuadraticForm _)).contDiffAt.smul
      (hf.contDiffAt.comp p (contDiffAt_rankOneCayleyMatrix r hp))

private def recoverCayley (A : Mat) : V := ((A 0 0).im, ⟨(A 0 1).im, -(A 0 1).re⟩)

private theorem continuous_recoverCayley : Continuous recoverCayley := by
  have h₀ : Continuous (fun A : Mat => A 0 0) := (continuous_apply 0).comp (continuous_apply 0)
  have h₁ : Continuous (fun A : Mat => A 0 1) := (continuous_apply 1).comp (continuous_apply 0)
  exact (Complex.continuous_im.comp h₀).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp h₁).prodMk (Complex.continuous_re.comp h₁).neg))

private theorem recover_rankOneCayley (r : ℕ) (p : V) :
    recoverCayley (rankOneCayleyMatrix r p) = (2 / (1 + q r p)) • p := by
  rcases p with ⟨x, z⟩
  let a := (1 - q r (x, z)) / (1 + q r (x, z))
  let b := 2 / (1 + q r (x, z))
  change recoverCayley (a • (1 : Mat) + b • rankOneLieMatrix r (0, x, z)) = b • (x, z)
  apply Prod.ext
  · simp [recoverCayley, rankOneLieMatrix_entries, Matrix.smul_apply,
      Complex.real_smul, Complex.mul_im]
  · apply Complex.ext <;> simp [recoverCayley, rankOneLieMatrix_entries,
      Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem hasCompactSupport_cayleyTest (r : ℕ) {f : Mat → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (cayleyTest r f) := by
  obtain ⟨K, hK, hfK⟩ := exists_compact_iff_hasCompactSupport.mpr hf
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hK.image continuous_recoverCayley).isBounded
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨closedBall 0 R, isCompact_closedBall _ _, fun p hp => ?_⟩
  by_contra hp0
  have hq : |q r p| < 1 / 2 := lt_of_not_ge (fun h => hp0 (by
    simp only [cayleyTest, cayleyCutoff_zero h, zero_smul]))
  have hk : rankOneCayleyMatrix r p ∈ K := by
    by_contra hk
    exact hp0 (by simp only [cayleyTest, hfK _ hk, smul_zero])
  have hb : 1 ≤ 2 / (1 + q r p) := by
    have hh := abs_lt.mp hq
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hm := hR (mem_image_of_mem recoverCayley hk)
  rw [recover_rankOneCayley, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hb)] at hm
  apply hp
  rw [mem_closedBall, dist_zero_right]
  exact (le_mul_of_one_le_left (norm_nonneg p) hb).trans hm

/-- The normalized orbital integral at the Cayley image of a rank-one point. -/
def rankOneCayleyOrbitalIntegral (r : ℕ) (p : V) (f : Mat → ℂ) : ℂ :=
  rankOneNormalizedOrbitIntegral r p (f ∘ rankOneCayleyMatrix r)

private theorem cayleyTest_eq_on_orbit (r : ℕ) (p : V) (f : Mat → ℂ) (hs : |q r p| ≤ 1 / 4) :
    EqOn (cayleyTest r f) (f ∘ rankOneCayleyMatrix r) (rankOneOrbit r p) := by
  intro y hy
  obtain ⟨g, rfl⟩ := (mem_rankOneOrbit_iff r p y).mp hy
  simp only [cayleyTest, rankOneQuadraticForm_adjointEquiv, cayleyCutoff_eq_one hs, one_smul,
    Function.comp_apply]

private theorem normalizedOrbitIntegral_cayleyTest (r : ℕ) (p : V) (f : Mat → ℂ)
    (hs : |q r p| ≤ 1 / 4) (hc : IsClosed (rankOneOrbit r p)) :
    rankOneNormalizedOrbitIntegral r p (cayleyTest r f) = rankOneCayleyOrbitalIntegral r p f := by
  dsimp only [rankOneCayleyOrbitalIntegral, rankOneNormalizedOrbitIntegral]
  rw [setIntegral_congr_fun hc.measurableSet (cayleyTest_eq_on_orbit r p f hs)]

/-- The Cayley orbit integral is the integral over the compatible unitary quotient when
its measure is the trace-normalized scalar multiple of the pulled-back fiber measure. -/
theorem integral_rankOneCayleyOrbitMap_eq {r : ℕ} {p : V}
    [MeasurableSpace (LeftQuotient (rankOneCentralizer r p))]
    [BorelSpace (LeftQuotient (rankOneCentralizer r p))]
    (hc : IsClosed (rankOneOrbit r p)) (ν : Measure (LeftQuotient (rankOneCentralizer r p)))
    (hν : ν = ENNReal.ofReal ((Real.sqrt |q r p|)⁻¹) • rankOneQuotientFiberMeasure hc)
    (hs : |q r p| ≤ 1 / 4) {f : Mat → ℂ} (hf : ContDiff ℝ ∞ f) :
    (∫ z, f (rankOneCayleyMatrix r (rankOneOrbitMap hc z)) ∂ν) = rankOneCayleyOrbitalIntegral r p f := by
  calc
    _ = ∫ z, cayleyTest r f (rankOneOrbitMap hc z) ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      have hz : rankOneOrbitMap hc z ∈ rankOneOrbit r p := by
        rw [← range_rankOneOrbitMap hc]
        exact mem_range_self z
      exact (cayleyTest_eq_on_orbit r p f hs hz).symm
    _ = _ := (integral_rankOneOrbitMap_eq_normalized hc ν hν (contDiff_cayleyTest r hf).continuous).trans
      (normalizedOrbitIntegral_cayleyTest r p f hs hc)

/-- The trace-normalized rank-one group limit through the Cayley chart at the identity. -/
def HarrisShelstadRankOneCayleyLimitStatement : Prop :=
  ∀ (f : Mat → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun t : ℝ => rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative (-t)) f -
      rankOneCayleyOrbitalIntegral 1 (0, (t : ℂ)) f)
      (𝓝[>] 0) (𝓝 (-(2 * π : ℝ) • f 1)) ∧
    Tendsto (fun t : ℝ => rankOneCayleyOrbitalIntegral 2 (0, (t : ℂ)) f)
      (𝓝[>] 0) (𝓝 ((2 * π : ℝ) • f 1))

theorem harrisShelstadRankOneCayleyLimit : HarrisShelstadRankOneCayleyLimitStatement := by
  intro f hf hfc
  have hv (r : ℕ) : cayleyTest r f (0, 0) = f 1 := by
    have hq : q r (0 : V) = 0 := by simp [rankOneQuadraticForm]
    have hb : cayleyCutoff 0 = 1 := cayleyCutoff_eq_one (by norm_num)
    change cayleyCutoff (q r (0 : V)) • f (rankOneCayleyMatrix r 0) = f 1
    rw [hq, hb, one_smul, rankOneCayleyMatrix_zero]
  have hl (r : ℕ) := (contDiff_cayleyTest r hf).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_cayleyTest r hfc) (by simp)
  obtain ⟨L, hL⟩ := hl 1
  obtain ⟨L', hL'⟩ := hl 2
  have hsmall : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  have htSq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : t ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  constructor
  · have hindef := (harrisShelstadRankOneOrbitalLimit _ L hL (hasCompactSupport_cayleyTest 1 hfc)).1
    rw [hv] at hindef
    refine hindef.congr' ?_
    filter_upwards [hsmall] with t ht
    have hpos : 0 < t := ht.1
    have he (u : ℝ) (hu : u ≠ 0) (hdu : u ^ 2 ≤ 1 / 4) :
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative u) (cayleyTest 1 f) =
          rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative u) f := by
      apply normalizedOrbitIntegral_cayleyTest
      · change |rankOneQuadraticForm (-1) (rankOneEllipticRepresentative u)| ≤ _
        rwa [rankOneQuadraticForm_ellipticRepresentative, abs_of_nonneg (sq_nonneg _)]
      · rw [rankOneOrbit_ellipticRepresentative hu]
        exact harrisShelstadRankOneClosedOrbits.1 u hu
    rw [he t hpos.ne' (htSq ht), he (-t) (neg_ne_zero.mpr hpos.ne') (by simpa only [neg_sq] using htSq ht),
      normalizedOrbitIntegral_cayleyTest 1 (0, (t : ℂ)) f _ (harrisShelstadRankOneClosedOrbits.2.1 t hpos)]
    simpa [rankOneSignatureSign, rankOneQuadraticForm, Complex.normSq_ofReal, ← pow_two] using (htSq ht)
  · have hdef := (harrisShelstadRankOneOrbitalLimit _ L' hL' (hasCompactSupport_cayleyTest 2 hfc)).2
    rw [hv] at hdef
    refine hdef.congr' ?_
    filter_upwards [hsmall] with t ht
    apply normalizedOrbitIntegral_cayleyTest
    · simpa [rankOneSignatureSign, rankOneQuadraticForm, Complex.normSq_ofReal, ← pow_two] using (htSq ht)
    · rw [rankOneOrbit_definiteRepresentative, ← rankOneOrbit_definite]
      exact harrisShelstadRankOneClosedOrbits.2.2 t

theorem harrisShelstadRankOneCayleyLimit_of_split_vanishing {f : Mat → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hvan : ∀ᶠ t : ℝ in 𝓝[>] 0, rankOneCayleyOrbitalIntegral 1 (0, (t : ℂ)) f = 0) :
    Tendsto (fun t : ℝ => rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative t) f +
      rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative (-t)) f)
      (𝓝[>] 0) (𝓝 (-(2 * π : ℝ) • f 1)) := by
  refine (harrisShelstadRankOneCayleyLimit f hf hfc).1.congr' ?_
  filter_upwards [hvan] with t ht
  rw [ht, sub_zero]

end Langlands.Shimura.KottwitzReal
