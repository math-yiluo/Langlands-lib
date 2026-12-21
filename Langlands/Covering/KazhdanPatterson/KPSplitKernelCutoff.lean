import Langlands.Covering.KazhdanPatterson.KPSplitAverageSmooth
import Langlands.Global.ArchimedeanCharacterSmoothness
import Langlands.Global.HeckeNormPower
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Lifting a kernel modulo the split centre to a compact test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology NNReal
open MeasureTheory Set

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL AdelicBlockDeterminantCharacter

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem smooth_kpMeanLogDet :
    ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℝ) ∞
      (fun x => kpMeanLogDet K n ((archimedeanGLCoordinates K n).symm x)) := by
  let e := (archimedeanGLCoordinates K n).symm
  let u (x : ArchimedeanGL K n) : ℝ := (infiniteDeterminantNorm K n (e x) : ℝ≥0)
  have hu : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℝ) ∞ u := by
    have h := (HeckeCharacter.normPower K 1).contMDiff_adelicDeterminant_ofInfinite n
    refine (Complex.reCLM.contDiff.contMDiff.comp h).congr fun x => ?_
    change u x = (HeckeCharacter.normPower K 1 (ideleClassMap K
      (AdelicGL.determinant K n (AdelicGL.ofInfinite K n (e x)))) : ℂ).re
    rw [HeckeCharacter.normPower_apply, IdeleAbsoluteValue.ideleClass_class,
      AdelicGL.determinant_ofInfinite, IdeleAbsoluteValue.full_infiniteIdelesInclusion, one_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_log]
    · rfl
    · exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hl : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (u x)) := by
    intro x
    have hn : u x ≠ 0 := NNReal.coe_ne_zero.mpr (infiniteDeterminantNorm K n (e x)).ne_zero
    exact (Real.contDiffAt_log.mpr hn).contMDiffAt.comp x (hu x)
  exact (contDiff_id.div_const (n : ℝ)).contMDiff.comp hl

variable {K n}

/-- Lift using a normalized bump with arbitrary centre and radii on the height line. -/
def IsKPSplitKernel.cutoff {f : InfiniteAdelicGL K n → ℂ} (hf : IsKPSplitKernel f)
    (hn : 0 < n) {s : ℝ} (b : ContDiffBump s) : SmoothCompactKernel K n :=
  ⟨⟨fun g => (b.normed volume (kpMeanLogDet K n g) : ℂ) * f g, by
    have hb : ContDiff ℝ ∞ (fun t => (b.normed volume t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp b.contDiff_normed
    exact (contDiff_mul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2)).contMDiff.comp
      ((hb.contMDiff.comp (smooth_kpMeanLogDet K n)).prodMk_space hf.smooth)⟩, by
    apply hf.compact_height_mul hn (w := fun t => (b.normed volume t : ℂ))
    exact (b.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero⟩

namespace IsKPSplitKernel
variable {f : InfiniteAdelicGL K n → ℂ} (hf : IsKPSplitKernel f) (hn : 0 < n)
  {s : ℝ} (b : ContDiffBump s)

@[simp] theorem average_cutoff : kpArchSplitAverage (hf.cutoff hn b) = f := by
  funext g
  change (∫ t : ℝ, (b.normed volume (kpMeanLogDet K n (kpLogScalar K n t * g)) : ℂ) *
    f (kpLogScalar K n t * g)) = f g
  simp only [kpMeanLogDet_scalar K n hn, hf.invariant, integral_mul_const,
    integral_complex_ofReal, integral_add_right_eq_self (b.normed volume), b.integral_normed,
    Complex.ofReal_one, one_mul]

theorem tsupport_cutoff : tsupport (hf.cutoff hn b).val.val ⊆
    kpMeanLogDet K n ⁻¹' Metric.closedBall s b.rOut := by
  refine closure_minimal ?_ (Metric.isClosed_closedBall.preimage (continuous_kpMeanLogDet K n))
  intro x hx
  change (b.normed volume (kpMeanLogDet K n x) : ℂ) * f x ≠ 0 at hx
  rw [← b.tsupport_normed_eq (μ := volume)]
  exact subset_tsupport _ (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp hx).1)

end IsKPSplitKernel

/-- The range of split averaging is unchanged on restricting to tests supported
in any prescribed neighbourhood of any fixed height. -/
theorem isKPSplitKernel_iff_exists_supported (hn : 0 < n) {s : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 s)
    (f : InfiniteAdelicGL K n → ℂ) : IsKPSplitKernel f ↔
      ∃ k : SmoothCompactKernel K n, kpArchSplitAverage k = f ∧
        tsupport k.val.val ⊆ kpMeanLogDet K n ⁻¹' U := by
  constructor
  · intro hf
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    let b : ContDiffBump s := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    exact ⟨hf.cutoff hn b, hf.average_cutoff hn b,
      (hf.tsupport_cutoff hn b).trans (preimage_mono
        ((Metric.closedBall_subset_ball (show b.rOut < ε from half_lt_self hε)).trans hsub))⟩
  · rintro ⟨k, rfl, -⟩
    exact isKPSplitKernel_average hn k

end Langlands.KazhdanPatterson
