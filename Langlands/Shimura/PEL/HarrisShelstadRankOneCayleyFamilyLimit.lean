import Langlands.Shimura.PEL.HarrisShelstadRankOneCayleyLimit
import Langlands.Shimura.PEL.HarrisShelstadRankOneFamilyLimit

/-! The rank-one group orbital limits in Cayley coordinates for tests depending on a parameter. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix.Norms.Operator Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation:max "q" r:max p:max => rankOneQuadraticForm (rankOneSignatureSign r) p

universe u

variable {Y : Type u}

private def familyCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def familyCayleyTest (r : ℕ) (G : Mat × Y → ℂ) (x : V × Y) : ℂ :=
  familyCutoff (q r x.1) • G (rankOneCayleyMatrix r x.1, x.2)

private theorem familyCutoff_eq_one {s : ℝ} (hs : |s| ≤ 1 / 4) : familyCutoff s = 1 :=
  familyCutoff.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq, familyCutoff] using hs)

private theorem familyCutoff_zero {s : ℝ} (hs : 1 / 2 ≤ |s|) : familyCutoff s = 0 :=
  familyCutoff.zero_of_le_dist (by simpa [Real.dist_eq, familyCutoff] using hs)

private theorem contDiff_quadratic (ε : ℝ) : ContDiff ℝ ∞ (rankOneQuadraticForm ε) := by
  have hre : ContDiff ℝ ∞ (fun p : V => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : V => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  unfold rankOneQuadraticForm
  simp only [Complex.normSq_apply]
  fun_prop

private theorem contDiffAt_cayley (r : ℕ) {p : V} (hp : q r p ≠ -1) :
    ContDiffAt ℝ ∞ (rankOneCayleyMatrix r) p := by
  let s := rankOneQuadraticForm (rankOneSignatureSign r)
  have hs : ContDiffAt ℝ ∞ s p := (contDiff_quadratic _).contDiffAt
  have hden : 1 + s p ≠ 0 := fun h => hp (by linarith)
  have ha := (contDiffAt_const (c := (1 : ℝ))).sub hs |>.div (contDiffAt_const.add hs) hden
  have hb := (contDiffAt_const (c := (2 : ℝ))).div (contDiffAt_const.add hs) hden
  have hY : ContDiff ℝ ∞ (fun p : V => rankOneLieMatrix r (0, p)) :=
    (rankOneLieMatrix r).toContinuousLinearMap.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact (ha.smul contDiffAt_const).add (hb.smul hY.contDiffAt)

private theorem contDiff_familyCayleyTest [NormedAddCommGroup Y] [NormedSpace ℝ Y] (r : ℕ)
    {G : Mat × Y → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (familyCayleyTest r G) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  have hcont : Continuous (fun z : V × Y => q r z.1) :=
    (continuous_rankOneQuadraticForm _).comp continuous_fst
  by_cases hp : q r x.1 = -1
  · have hn : ∀ᶠ z in 𝓝 x, q r z.1 < -(1 / 2) :=
      hcont.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [hp]; norm_num))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    have hb : (1 / 2 : ℝ) ≤ |q r z.1| := by rw [abs_of_neg (by linarith)]; linarith
    simp only [familyCayleyTest, familyCutoff_zero hb, zero_smul]
  · have h1 : ContDiffAt ℝ ∞ (fun z : V × Y => familyCutoff (q r z.1)) x :=
      (familyCutoff.contDiff.comp ((contDiff_quadratic _).comp contDiff_fst)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : V × Y => G (rankOneCayleyMatrix r z.1, z.2)) x :=
      hG.contDiffAt.comp x (((contDiffAt_cayley r hp).comp x contDiffAt_fst).prodMk contDiffAt_snd)
    exact h1.smul h2

private def recoverPoint (A : Mat) : V := ((A 0 0).im, ⟨(A 0 1).im, -(A 0 1).re⟩)

private theorem continuous_recoverPoint : Continuous recoverPoint := by
  have h₀ : Continuous (fun A : Mat => A 0 0) := (continuous_apply 0).comp (continuous_apply 0)
  have h₁ : Continuous (fun A : Mat => A 0 1) := (continuous_apply 1).comp (continuous_apply 0)
  exact (Complex.continuous_im.comp h₀).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.comp h₁).prodMk (Complex.continuous_re.comp h₁).neg))

private theorem recoverPoint_cayley (r : ℕ) (p : V) :
    recoverPoint (rankOneCayleyMatrix r p) = (2 / (1 + q r p)) • p := by
  rcases p with ⟨x, z⟩
  let a := (1 - q r (x, z)) / (1 + q r (x, z))
  let b := 2 / (1 + q r (x, z))
  change recoverPoint (a • (1 : Mat) + b • rankOneLieMatrix r (0, x, z)) = b • (x, z)
  apply Prod.ext
  · simp [recoverPoint, rankOneLieMatrix_entries, Matrix.smul_apply,
      Complex.real_smul, Complex.mul_im]
  · apply Complex.ext <;> simp [recoverPoint, rankOneLieMatrix_entries,
      Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im]

private theorem hasCompactSupport_familyCayleyTest [PseudoMetricSpace Y] (r : ℕ) {G : Mat × Y → ℂ}
    (hG : HasCompactSupport G) : HasCompactSupport (familyCayleyTest r G) := by
  obtain ⟨K, hK, hGK⟩ := exists_compact_iff_hasCompactSupport.mpr hG
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hK.image (continuous_recoverPoint.comp continuous_fst)).isBounded
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨closedBall 0 R ×ˢ (Prod.snd '' K),
    (isCompact_closedBall _ _).prod (hK.image continuous_snd), fun x hx => ?_⟩
  by_contra hx0
  have hq : |q r x.1| < 1 / 2 := lt_of_not_ge (fun h => hx0 (by
    simp only [familyCayleyTest, familyCutoff_zero h, zero_smul]))
  have hk : (rankOneCayleyMatrix r x.1, x.2) ∈ K := by
    by_contra hk
    exact hx0 (by simp only [familyCayleyTest, hGK _ hk, smul_zero])
  have hb : 1 ≤ 2 / (1 + q r x.1) := by
    have hh := abs_lt.mp hq
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hm : recoverPoint (rankOneCayleyMatrix r x.1) ∈ closedBall (0 : V) R :=
    hR (mem_image_of_mem (recoverPoint ∘ Prod.fst) hk)
  rw [recoverPoint_cayley, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hb)] at hm
  apply hx
  refine ⟨?_, ⟨_, hk, rfl⟩⟩
  rw [mem_closedBall, dist_zero_right]
  exact (le_mul_of_one_le_left (norm_nonneg _) hb).trans hm

private theorem familyCayleyTest_zero (r : ℕ) (G : Mat × Y → ℂ) (y : Y) :
    familyCayleyTest r G ((0, 0), y) = G (1, y) := by
  have hq : q r (0 : V) = 0 := by simp [rankOneQuadraticForm]
  have hb : familyCutoff 0 = 1 := familyCutoff_eq_one (by norm_num)
  change familyCutoff (q r (0 : V)) • G (rankOneCayleyMatrix r 0, y) = G (1, y)
  rw [hq, hb, one_smul, rankOneCayleyMatrix_zero]

private theorem normalized_familyCayleyTest (r : ℕ) (p : V) (G : Mat × Y → ℂ) (y : Y)
    (hs : |q r p| ≤ 1 / 4) (hc : IsClosed (rankOneOrbit r p)) :
    rankOneNormalizedOrbitIntegral r p (fun p' => familyCayleyTest r G (p', y)) =
      rankOneCayleyOrbitalIntegral r p (fun A => G (A, y)) := by
  have heq : EqOn (fun p' => familyCayleyTest r G (p', y))
      ((fun A => G (A, y)) ∘ rankOneCayleyMatrix r) (rankOneOrbit r p) := by
    intro z hz
    obtain ⟨g, rfl⟩ := (mem_rankOneOrbit_iff r p z).mp hz
    simp only [familyCayleyTest, rankOneQuadraticForm_adjointEquiv, familyCutoff_eq_one hs,
      one_smul, Function.comp_apply]
  dsimp only [rankOneCayleyOrbitalIntegral, rankOneNormalizedOrbitIntegral]
  rw [setIntegral_congr_fun hc.measurableSet heq]

/-- For a smooth compactly supported test on `2 × 2` complex matrices that also depends on a
parameter in `Y`, the trace-normalized rank-one Cayley orbital sums converge jointly as `t → 0⁺`
and `y → y₀`: the elliptic sheets minus the split orbit tend to `-2π` times the value at the
identity and the definite orbit to `2π` times it. -/
def HarrisShelstadRankOneCayleyFamilyLimitStatement : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : Mat × Y → ℂ),
    ContDiff ℝ ∞ G → HasCompactSupport G → ∀ y₀ : Y,
    Tendsto (fun x : ℝ × Y =>
      rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative x.1) (fun A => G (A, x.2)) +
        rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative (-x.1))
          (fun A => G (A, x.2)) -
        rankOneCayleyOrbitalIntegral 1 (0, (x.1 : ℂ)) (fun A => G (A, x.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 (-(2 * π : ℝ) • G (1, y₀))) ∧
    Tendsto (fun x : ℝ × Y => rankOneCayleyOrbitalIntegral 2 (0, (x.1 : ℂ)) (fun A => G (A, x.2)))
      (𝓝[>] 0 ×ˢ 𝓝 y₀) (𝓝 ((2 * π : ℝ) • G (1, y₀)))

theorem harrisShelstadRankOneCayleyFamilyLimit :
    HarrisShelstadRankOneCayleyFamilyLimitStatement.{u} := by
  intro Y _ _ G hG hGc y₀
  have hcd (r : ℕ) : ContDiff ℝ 1 (familyCayleyTest r G) :=
    (contDiff_familyCayleyTest r hG).of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))
  obtain ⟨h1, -⟩ := tendsto_rankOneOrbitalLimit_contDiff (hcd 1)
    (hasCompactSupport_familyCayleyTest 1 hGc) y₀
  obtain ⟨-, h2⟩ := tendsto_rankOneOrbitalLimit_contDiff (hcd 2)
    (hasCompactSupport_familyCayleyTest 2 hGc) y₀
  rw [familyCayleyTest_zero] at h1 h2
  have hsmall : ∀ᶠ x : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 y₀, x.1 ∈ Ioo (0 : ℝ) (1 / 2) :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT (by norm_num))
  have htSq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : t ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  have hsplit1 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : |q 1 (0, (t : ℂ))| ≤ 1 / 4 := by
    simpa [rankOneSignatureSign, rankOneQuadraticForm, Complex.normSq_ofReal, ← pow_two]
      using htSq ht
  have hsplit2 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : |q 2 (0, (t : ℂ))| ≤ 1 / 4 := by
    simpa [rankOneSignatureSign, rankOneQuadraticForm, Complex.normSq_ofReal, ← pow_two]
      using htSq ht
  constructor
  · refine h1.congr' ?_
    filter_upwards [hsmall] with x hx
    have hpos : 0 < x.1 := hx.1
    have he (u : ℝ) (hu : u ≠ 0) (hdu : u ^ 2 ≤ 1 / 4) :
        rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative u)
            (fun p => familyCayleyTest 1 G (p, x.2)) =
          rankOneCayleyOrbitalIntegral 1 (rankOneEllipticRepresentative u)
            (fun A => G (A, x.2)) := by
      apply normalized_familyCayleyTest
      · change |rankOneQuadraticForm (-1) (rankOneEllipticRepresentative u)| ≤ _
        rwa [rankOneQuadraticForm_ellipticRepresentative, abs_of_nonneg (sq_nonneg _)]
      · rw [rankOneOrbit_ellipticRepresentative hu]
        exact harrisShelstadRankOneClosedOrbits.1 u hu
    rw [he x.1 hpos.ne' (htSq hx), he (-x.1) (neg_ne_zero.mpr hpos.ne')
        (by simpa only [neg_sq] using htSq hx),
      normalized_familyCayleyTest 1 (0, (x.1 : ℂ)) G x.2 (hsplit1 hx)
        (harrisShelstadRankOneClosedOrbits.2.1 x.1 hpos)]
  · refine h2.congr' ?_
    filter_upwards [hsmall] with x hx
    apply normalized_familyCayleyTest 2 (0, (x.1 : ℂ)) G x.2 (hsplit2 hx)
    rw [rankOneOrbit_definiteRepresentative, ← rankOneOrbit_definite]
    exact harrisShelstadRankOneClosedOrbits.2.2 x.1

end Langlands.Shimura.KottwitzReal
