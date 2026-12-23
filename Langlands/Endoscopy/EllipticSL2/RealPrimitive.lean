import Langlands.Endoscopy.EllipticSL2.RealRadial
import Langlands.Endoscopy.EllipticSL2.RealSheets
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compact tests recovering the even part of a plane function -/

noncomputable section

open scoped ContDiff Real

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

/-- The test agrees with a derivative in the height variable on both sheets. -/
def Transverse (H : ℝ × ℝ → ℂ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) : Prop :=
  ∀ (a w : ℝ) (y : ℝ × ℝ), ‖y‖ ≤ |w| → f ((a,w),y) = deriv (fun u => H (a,u)) w

variable {H : ℝ × ℝ → ℂ} {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

theorem exists_transverse (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H) :
    ∃ f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Transverse H f := by
  let D := fun p : ℝ × ℝ => fderiv ℝ H p (0,1)
  have hd : ContDiff ℝ ∞ D :=
    (hH.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const
  have hk : HasCompactSupport D := hK.fderiv_apply ℝ (0,1)
  obtain ⟨R,hR⟩ := hk.isBounded.exists_norm_le
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun p => φ p.2 • D p.1, (φ.contDiff.comp contDiff_snd).smul (hd.comp contDiff_fst),
    ?_, ?_⟩
  · refine HasCompactSupport.intro (hk.prod φ.hasCompactSupport) ?_
    rintro ⟨p,y⟩ h
    by_cases hp : p ∈ tsupport D
    · have hy : y ∉ tsupport φ := fun hy => h ⟨hp,hy⟩
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero]
  · intro a w y hy
    have hline : HasDerivAt (fun u => (a,u)) ((0,1) : ℝ × ℝ) w :=
      (hasDerivAt_const w a).prodMk (hasDerivAt_id' w)
    have hD : deriv (fun u => H (a,u)) w = D (a,w) :=
      (((hH.differentiable (by simp)) (a,w)).hasFDerivAt.comp_hasDerivAt w hline).deriv
    rw [hD]
    change φ y • D (a,w) = D (a,w)
    by_cases hp : (a,w) ∈ tsupport D
    · have hw : |w| ≤ R := by
        simpa only [Real.norm_eq_abs] using (norm_snd_le (a,w)).trans (hR (a,w) hp)
      have hm : y ∈ Metric.closedBall (0 : ℝ × ℝ) φ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hy.trans hw).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      rw [φ.one_of_mem_closedBall hm, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero]

private theorem height_eq {d b : ℝ} (hd : d < 0) (a : ℝ) (y : ℝ × ℝ) :
    Real.sqrt (radicand d ((a,b),y)) =
      height (Real.sqrt (-d) * b) (Real.sqrt (y.1 ^ 2 + y.2 ^ 2)) := by
  unfold height radicand
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (neg_nonneg.mpr hd.le)]
  congr 1
  ring

private theorem norm_le_height {d b : ℝ} (hd : d < 0) (a : ℝ) (y : ℝ × ℝ) :
    ‖y‖ ≤ Real.sqrt (radicand d ((a,b),y)) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hn := mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg b)
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;>
    simp only [radicand] <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2]

theorem Transverse.integral_eq {d b : ℝ} (he : Transverse H f) (hd : d < 0) (hb : b ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    integral d f (a,b) = -(2 * (π : ℂ) *
      (H (a,Real.sqrt (-d) * b) + H (a,-(Real.sqrt (-d) * b)))) := by
  have hs : HasCompactSupport (fun u => H (a,u)) := by
    refine HasCompactSupport.intro (hK.image continuous_snd) ?_
    intro u hu
    exact image_eq_zero_of_notMem_tsupport (x := (a,u)) (fun h => hu ⟨(a,u),h,rfl⟩)
  have hn : Real.sqrt (-d) * b ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hd)).ne' hb
  refine Eq.trans ?_ (radial_integral hn (hH.comp (contDiff_const.prodMk contDiff_id)) hs)
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hy := (norm_le_height (b := b) hd a y).trans (le_abs_self _)
  rw [density_regular hf hd hb, he a _ y hy, he a (-Real.sqrt _) y (by rwa [abs_neg]),
    height_eq hd]
  rfl

end Langlands.Endoscopy.EllipticSL2.RealSheets
