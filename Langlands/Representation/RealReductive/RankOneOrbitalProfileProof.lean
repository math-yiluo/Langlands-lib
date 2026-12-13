import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.EvenSquaredParameter
import Langlands.Representation.RealReductive.RankOneOrbitalProfileStatement
import Langlands.Representation.RealReductive.UnitaryRankOneSheetProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The two elliptic sheets and the split orbital profile -/

noncomputable section

open Filter Topology MeasureTheory Set Langlands.Analysis Langlands.Shimura.KottwitzReal
open scoped ContDiff Real

namespace Langlands.RealReductive

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

open private angleIntegral polarTest fiber_eq_split
  from Langlands.Shimura.PEL.HarrisShelstadRankOneFiberLimit

local notation "V" => ℝ × ℂ

private theorem angle_even (f : V → ℂ) (x r : ℝ) :
    angleIntegral f (x,-r) = angleIntegral f (x,r) := by
  let h := polarTest f (x,r)
  have he : polarTest f (x,-r) = fun θ => h (θ + π) := by
    funext θ
    simp only [h, polarTest, Complex.polarCoord_symm_apply, Real.cos_add_pi, Real.sin_add_pi,
      Complex.ofReal_neg]
    congr 2
    ring
  have hp : Function.Periodic h (2*π) := by
    intro θ
    simp only [h, polarTest, Complex.polarCoord_symm_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  unfold angleIntegral
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le hπ,
    he, intervalIntegral.integral_comp_add_right, neg_add_cancel, ← two_mul]
  simpa only [zero_add, show -π + 2 * π = π by ring] using hp.intervalIntegral_add_eq 0 (-π)

private theorem smooth_angle {φ : E × V → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ =>
      angleIntegral (fun z => φ (p.1.1,z)) (p.1.2,p.2)) := by
  let g (p : ((E × ℝ) × ℝ) × ℝ) :=
    polarTest (fun z => φ (p.1.1.1,z)) (p.1.1.2,p.1.2) p.2
  have hg : ContDiff ℝ ∞ g := by
    simp only [g, polarTest, Complex.polarCoord_symm_apply]
    apply hφ.comp
    have hreal : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop (disch := assumption)
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  simpa only [angleIntegral, intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo, g]
    using contDiff_intervalIntegral_of_joint hg hπ

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private theorem profile_fixed_interval {h : E × ℝ → F} (hh : ContDiff ℝ n h)
    {a b : ℝ} (hab : a ≤ b) : ContDiff ℝ n (fun x => ∫ t in a..b, h (x, t)) := by
  let S := Icc a b
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure S := volume.comap Subtype.val
  have hS : MeasurableSet S := measurableSet_Icc
  have : IsFiniteMeasure μ := ⟨by
    change volume.comap (Subtype.val : S → ℝ) univ < ⊤
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hs) _ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let j : C(S, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let H (x : E) : C(S, F) :=
    ⟨fun t => h (x, t.val), hh.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hH : ContDiff ℝ n H := by
    apply contDiffOn_univ.mp
    exact contDiffOn_compactFamily_of_joint (f := H) j isOpen_univ isOpen_univ
      (fun _ => mem_univ _) hh.contDiffOn (fun _ _ _ => rfl)
  have heq : (fun x => ∫ t in a..b, h (x, t)) = fun x => compactContinuousIntegralCLM μ (H x) := by
    funext x
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      compactContinuousIntegralCLM_apply]
    exact (integral_subtype_comap hS (fun t => h (x, t))).symm
  rw [heq]
  exact (compactContinuousIntegralCLM μ).contDiff.comp hH

/-- Integrating up to a variable endpoint preserves joint finite differentiability. -/
private theorem profile_variable_interval {h : ℝ × E → F} (hh : ContDiff ℝ n h) (a : ℝ) :
    ContDiff ℝ n (fun p : ℝ × E => ∫ t in a..p.1, h (t, p.2)) := by
  let g : (ℝ × E) × ℝ → F := fun q => h ((q.1.1 - a) * q.2 + a, q.1.2)
  have hg : ContDiff ℝ n g := hh.comp (by fun_prop)
  have hI := profile_fixed_interval hg (show (0 : ℝ) ≤ 1 from zero_le_one)
  have heq : (fun p : ℝ × E => ∫ t in a..p.1, h (t, p.2)) =
      fun p => (p.1 - a) • ∫ t in (0 : ℝ)..1, g (p, t) := by
    funext p
    change _ = (p.1 - a) • ∫ t in (0 : ℝ)..1, (fun u => h (u, p.2)) ((p.1 - a) * t + a)
    simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun u => h (u, p.2)) (p.1 - a) a).symm
  rw [heq]
  exact (contDiff_fst.sub contDiff_const).smul hI

end

private theorem profiles_of_axial {R : ℝ} (hR : 0 < R) {f : V → ℂ} (hf : Continuous f)
    (hcut : ∀ p : V, p.1 ∉ Icc (-R) R → f p = 0)
    {J : ℝ → ℝ → ℂ} (hc : ∀ s, Continuous (J s))
    (he : ∀ s x, s ≤ x^2 → J s x = angleIntegral f (x, Real.sqrt (x^2-s)))
    {t : ℝ} (ht : t ≠ 0) (htR : |t| < R) :
    (t • rankOneNormalizedOrbitIntegral 1 (t,0) f =
      -((2 : ℝ)⁻¹ • ∫ x in -R..t, J (t^2) x) +
        (if 0 < t then (2 : ℝ)⁻¹ • ∫ x in -R..R, J (t^2) x else 0)) ∧
    (|t| • rankOneNormalizedOrbitIntegral 1 (0,(|t| : ℝ)) f =
      (2 : ℝ)⁻¹ • ∫ x in -R..R, J (-(t^2)) x) := by
  constructor
  · rcases lt_or_gt_of_ne ht with h|h
    · have hpos := neg_pos.mpr h
      rw [abs_of_neg h] at htR
      have hneg := smul_rankOneNormalizedOrbitIntegral_eq_sheetProfile hpos htR.le
        (hf.comp (show Continuous (fun p : V => (-p.1,p.2)) by fun_prop))
        (fun p hp => hcut (-p.1,p.2) (fun hd => (not_le_of_gt hp) (by
          simpa using neg_le_neg hd.1)))
      simp only [Function.comp_def] at hneg
      rw [← rankOneNormalizedOrbitIntegral_neg_axis hpos f, neg_neg, neg_smul] at hneg
      have hflip := intervalIntegral.integral_comp_neg (a := -t) (b := R) (J (t^2))
      rw [neg_neg] at hflip
      rw [ite_eq_right h.not_gt, add_zero, ← neg_inj, neg_neg, hneg,
        unitaryRankOneSheetProfile, unitaryRankOneRadialIntegral,
        ← hflip]
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le htR.le] at hx
      simp only [neg_sq]
      rw [he _ _ (by rw [neg_sq, ← neg_sq t]; exact
        (sq_le_sq₀ hpos.le (hpos.le.trans hx.1)).mpr hx.1), neg_sq]
      rfl
    · have htr := (le_abs_self t).trans htR.le
      rw [ite_eq_left h, smul_rankOneNormalizedOrbitIntegral_eq_sheetProfile h htr hf
        (fun p hp => hcut p (fun hd => hp.not_ge hd.2)),
        unitaryRankOneSheetProfile, unitaryRankOneRadialIntegral,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hc (t^2)).intervalIntegrable (-R) t) ((hc (t^2)).intervalIntegrable t R),
        smul_add, neg_add_cancel_left]
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le htr] at hx
      exact (he _ _ ((sq_le_sq₀ h.le (h.le.trans hx.1)).mpr hx.1)).symm
  · have hp := abs_pos.mpr ht
    rw [rankOneNormalizedOrbitIntegral_split hp, smul_inv_smul₀ hp.ne',
      fiber_eq_split hf hcut hp, rankOneSplitProfile,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hR.le)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    rw [he _ _ (by nlinarith [sq_nonneg t, sq_nonneg x]), sub_neg_eq_add]
    change angleIntegral f (x, √(x^2 + |t|^2)) = _
    rw [sq_abs]

/-- Finite-order profiles for the signed elliptic integral and the split integral. -/
theorem rankOneOrbitalProfile : RankOneOrbitalProfileStatement.{u} := by
  intro E _ _ _ φ hφ hcomp n
  obtain ⟨K,hK,hφK⟩ := exists_compact_iff_hasCompactSupport.mpr hcomp
  obtain ⟨M,hM⟩ := hK.bddAbove_image (continuous_fst.comp continuous_snd).norm.continuousOn
  let R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hcut (k : E) (p : V) (hp : p.1 ∉ Icc (-R) R) : φ (k,p) = 0 := by
    apply hφK
    intro h
    apply hp
    exact abs_le.mp (by simpa only [Real.norm_eq_abs, Function.comp_apply] using
      (hM ⟨(k,p), h, rfl⟩).trans (le_max_left M 1))
  obtain ⟨G,hG,hGe⟩ := exists_contDiff_of_even_sq n (smooth_angle hφ)
    (fun p r => angle_even _ _ _)
  let J (p : ℝ × E × ℝ) := G ((p.2.1,p.1),p.1^2-p.2.2)
  have hJ : ContDiff ℝ n J := hG.comp (by fun_prop)
  let U (p : ℝ × E × ℝ) := (2 : ℝ)⁻¹ • ∫ x in -R..p.1, J (x,p.2)
  have hU : ContDiff ℝ n U := (contDiff_const (c := (2 : ℝ)⁻¹)).smul (profile_variable_interval hJ (-R))
  refine ⟨fun p => -U (p.2,p.1,p.2^2), fun p => U (R,p),
    (hU.comp (by fun_prop)).neg.contDiffAt, (hU.comp (by fun_prop)).contDiffAt, ?_⟩
  have hsmall : ∀ᶠ p : E × ℝ in 𝓝 0, |p.2| < R :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using hR))
  filter_upwards [hsmall] with p hp ht
  exact profiles_of_axial hR (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    (hcut p.1) (J := fun s x => J (x,p.1,s))
    (fun s => hJ.continuous.comp (continuous_id.prodMk continuous_const))
    (fun s x hx => hGe (p.1,x) _ (sub_nonneg.mpr hx)) ht hp

end Langlands.RealReductive
