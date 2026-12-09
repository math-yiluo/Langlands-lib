import Langlands.Analysis.FixedSupportTestDerivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth pairings with fixed-support tests -/

open Filter Function Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Langlands.Analysis

noncomputable section

variable {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {K : Compacts A} {H : P × A → ℂ}

/-- Take a parameter slice of a jointly smooth family with common support. -/
def fixedSupportTestSlice (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (p : P) : 𝓓_{K}(A, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset (hH.comp (contDiff_const.prodMk contDiff_id))
    (fun x hx => by
      by_contra h
      exact hx (hK p x h))

@[simp]
theorem fixedSupportTestSlice_apply (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (p : P) (x : A) :
    fixedSupportTestSlice hH hK p x = H (p, x) := rfl

private theorem hasDerivAt_slice_line (hH : ContDiff ℝ ∞ H) (p v : P) (x : A) :
    HasDerivAt (fun t : ℝ => H (p + t • v, x)) (fderiv ℝ H (p, x) (v, 0)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => (p + t • v, x)) (v, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk (hasDerivAt_const _ _)
  have hd : HasFDerivAt H (fderiv ℝ H (p, x)) (p, x) :=
    (hH.differentiable (by simp) (p, x)).hasFDerivAt
  exact hd.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem contDiff_partial (hH : ContDiff ℝ ∞ H) (v : P) :
    ContDiff ℝ ∞ (fun q : P × A => fderiv ℝ H q (v, 0)) :=
  (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_zero (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (v : P) :
    ∀ p x, x ∉ (K : Set A) → fderiv ℝ H (p, x) (v, 0) = 0 := by
  intro p x hx
  have hz : HasDerivAt (fun t : ℝ => H (p + t • v, x)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hK (p + t • v) x hx)
  exact (hasDerivAt_slice_line hH p v x).unique hz

variable [FiniteDimensional ℝ P]

/-- Pair the parameter derivative of a test slice with a continuous real
linear functional, as a continuous linear map in the parameter direction. -/
def fixedSupportTestPairingFDeriv (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (T : 𝓓_{K}(A, ℂ) →L[ℝ] ℂ)
    (p : P) : P →L[ℝ] ℂ := by
  let g (v : P) := fixedSupportTestSlice (contDiff_partial hH v) (partial_zero hH hK v) p
  refine LinearMap.toContinuousLinearMap
    { toFun := fun v => T (g v)
      map_add' := fun v w => ?_
      map_smul' := fun c v => ?_ }
  · rw [← map_add]
    congr 1
    ext x
    change (fderiv ℝ H (p, x)) (v + w, 0) =
      (fderiv ℝ H (p, x)) (v, 0) + (fderiv ℝ H (p, x)) (w, 0)
    rw [← map_add]
    change (fderiv ℝ H (p, x)) (v + w, 0) = (fderiv ℝ H (p, x)) (v + w, 0 + 0)
    rw [zero_add]
  · rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    change (fderiv ℝ H (p, x)) (c • v, 0) = c • (fderiv ℝ H (p, x)) (v, 0)
    rw [← map_smul]
    simp

/-- Evaluate the derivative using any test representing the directional
parameter derivative on the slice. -/
theorem fixedSupportTestPairingFDeriv_apply (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (T : 𝓓_{K}(A, ℂ) →L[ℝ] ℂ)
    (p v : P) (g : 𝓓_{K}(A, ℂ)) (hg : ∀ x, g x = fderiv ℝ H (p, x) (v, 0)) :
    fixedSupportTestPairingFDeriv hH hK T p v = T g := by
  change T (fixedSupportTestSlice (contDiff_partial hH v) (partial_zero hH hK v) p) = T g
  congr 1
  ext x
  exact (hg x).symm

variable [FiniteDimensional ℝ A]

private theorem hasDerivAt_pairing_line (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (T : 𝓓_{K}(A, ℂ) →L[ℝ] ℂ)
    (p v : P) :
    HasDerivAt (fun t : ℝ => T (fixedSupportTestSlice hH hK (p + t • v)))
      (fixedSupportTestPairingFDeriv hH hK T p v) 0 := by
  let W (q : ℝ × A) := H (p + q.1 • v, q.2)
  have hW : ContDiff ℝ ∞ W :=
    hH.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)
  let g := fixedSupportTestSlice (contDiff_partial hH v) (partial_zero hH hK v) p
  have hg (x : A) : g x = fderiv ℝ W (0, x) (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    have hd : HasFDerivAt W (fderiv ℝ W (0, x)) (0, x) :=
      (hW.differentiable (by simp) (0, x)).hasFDerivAt
    have hcomp := hd.comp_hasDerivAt 0 hline
    exact (hasDerivAt_slice_line hH p v x).unique hcomp
  exact hasDerivAt_fixedSupportTestFamily (s := univ) isOpen_univ (mem_univ 0) hW
    (fun t => fixedSupportTestSlice hH hK (p + t • v)) (fun _ _ _ => rfl) g hg T

/-- The derivative of the pairing is the pairing with the parameter derivative
of the jointly smooth test family. -/
theorem hasFDerivAt_fixedSupportTestPairing (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (T : 𝓓_{K}(A, ℂ) →L[ℝ] ℂ) (p : P) :
    HasFDerivAt (fun q => T (fixedSupportTestSlice hH hK q))
      (fixedSupportTestPairingFDeriv hH hK T p) p := by
  let f (q : P) := T (fixedSupportTestSlice hH hK q)
  let D := fixedSupportTestPairingFDeriv hH hK T
  have hD : Continuous D := continuous_clm_apply.mpr fun v => by
    rw [← continuousOn_univ]
    exact T.continuous.comp_continuousOn (continuousOn_fixedSupportTestFamily
      (contDiff_partial hH v) _ (fun _ _ _ => rfl))
  change HasFDerivAt f (D p) p
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ q in 𝓝 p, ‖D q - D p‖ < ε :=
    hD.continuousAt.tendsto.eventually (eventually_norm_sub_lt (D p) hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  let v := q - p
  let z (t : ℝ) := p + t • v
  let r (t : ℝ) := f (z t) - t • D p v
  have hd (t : ℝ) : HasDerivAt (fun s => f (z s)) (D (z t) v) t := by
    have hl := hasDerivAt_pairing_line hH hK T (z t) v
    have hc := hl.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (show (0 : ℝ) = t - t by simp)
    change HasDerivAt ((fun s : ℝ => f (z t + s • v)) ∘ fun s : ℝ => s - t)
      ((1 : ℝ) • D (z t) v) t at hc
    have he : (fun s : ℝ => f (z t + s • v)) ∘ (fun s : ℝ => s - t) =
        fun s : ℝ => f (z s) := by
      funext s
      change f (p + t • v + (s - t) • v) = f (p + s • v)
      rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]
    simpa only [one_smul, he] using hc
  have hr (t : ℝ) : HasDerivAt r ((D (z t) - D p) v) t := by
    have hlin : HasDerivAt (fun s : ℝ => s • D p v) (D p v) t := by
      simpa using (hasDerivAt_id t).smul_const (D p v)
    exact (hd t).sub hlin
  have hzb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : z t ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm, show z t - p = t • v by simp [z]]
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans_lt
      (by simpa only [Metric.mem_ball, dist_eq_norm, v] using hq)
  have hnorm (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(D (z t) - D p) v‖ ≤ ε * ‖v‖ :=
    ((D (z t) - D p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hball (hzb t ht)).le (norm_nonneg v))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hr t).hasDerivWithinAt) hnorm
  have h0 : z 0 = p := by simp [z]
  have h1 : z 1 = q := by simp [z, v]
  simp only [r, h0, h1, zero_smul, one_smul, sub_zero] at hm
  have he : f q - D p v - f p = f q - f p - D p v := by abel
  rw [he] at hm
  exact hm

/-- Pairing a jointly smooth family of tests with one compact support against
a continuous real linear functional gives a smooth function of the parameter. -/
theorem contDiff_fixedSupportTestPairing (hH : ContDiff ℝ ∞ H)
    (hK : ∀ p x, x ∉ (K : Set A) → H (p, x) = 0) (T : 𝓓_{K}(A, ℂ) →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun p => T (fixedSupportTestSlice hH hK p)) := by
  apply contDiff_infty.mpr
  intro j
  induction j generalizing H with
  | zero =>
    apply contDiff_zero.mpr
    rw [← continuousOn_univ]
    exact T.continuous.comp_continuousOn
      (continuousOn_fixedSupportTestFamily hH _ (fun _ _ _ => rfl))
  | succ j ih =>
    simp only [Nat.cast_succ]
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun p => (hasFDerivAt_fixedSupportTestPairing hH hK T p).differentiableAt,
      by simp, fun v => ?_⟩
    have he : (fun p => fderiv ℝ (fun q => T (fixedSupportTestSlice hH hK q)) p v) =
        fun p => T (fixedSupportTestSlice (contDiff_partial hH v) (partial_zero hH hK v) p) := by
      funext p
      rw [(hasFDerivAt_fixedSupportTestPairing hH hK T p).fderiv]
      rfl
    rw [he]
    exact ih (contDiff_partial hH v) (partial_zero hH hK v)

end

end Langlands.Analysis
