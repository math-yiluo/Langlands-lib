import Langlands.Stabilization.Local.WeightedReal.HeightType
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Exponential bounds by integration by parts in the height variables -/

noncomputable section

open Langlands.Analysis MeasureTheory Set
open scoped ContDiff FourierTransform Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

private def pairingCLM (z : Fin n → ℂ) : V →L[ℝ] ℂ :=
  ∑ j, z j • Complex.ofRealCLM.comp (EuclideanSpace.proj j)

private theorem pairingCLM_apply (z : Fin n → ℂ) (x : V) :
    pairingCLM z x = ∑ j, z j * (x j : ℂ) := by
  simp [pairingCLM, EuclideanSpace.proj]

private def direction (j : Fin n) : V := WithLp.toLp 2 (Pi.single j (1 : ℝ))

private theorem pairingCLM_direction (z : Fin n → ℂ) (j : Fin n) :
    pairingCLM z (direction j) = z j := by
  rw [pairingCLM_apply, Finset.sum_eq_single j]
  · simp [direction]
  · intro k _ hk
    simp [direction, hk]
  · simp

private def phase (z : Fin n → ℂ) (x : V) := Complex.exp (pairingCLM z x)

private theorem heightLaplace_eq (f : V → ℂ) (z : Fin n → ℂ) :
    heightLaplace f z = ∫ x, phase z x * f x := by
  change (∫ x : V, Complex.exp (-∑ j, (-z) j * (x j : ℂ)) * f x) = _
  simp [phase, pairingCLM_apply, Finset.sum_neg_distrib]

private theorem phase_deriv (z : Fin n → ℂ) (j : Fin n) (x : V) :
    fderiv ℝ (phase z) x (direction j) = z j * phase z x := by
  unfold phase
  rw [((pairingCLM z).hasFDerivAt.cexp).fderiv]
  simp [pairingCLM_direction, mul_comm]

private def partialHeight (j : Fin n) (f : V → ℂ) (x : V) := fderiv ℝ f x (direction j)

private theorem partialHeight_smooth (j : Fin n) {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialHeight j f) := by
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem laplace_partialHeight (j : Fin n) {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (z : Fin n → ℂ) :
    heightLaplace (partialHeight j f) z = -(z j * heightLaplace f z) := by
  have hd : Differentiable ℝ (phase z) := fun x =>
    (pairingCLM z).hasFDerivAt.cexp.differentiableAt
  have hi (g : V → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) :
      Integrable (fun x => phase z x * g x) :=
    (hd.continuous.mul hg).integrable_of_hasCompactSupport (hc.mul_left (f := phase z))
  have hfg := hi f hf.continuous hs
  have hdf : Integrable (fun x => fderiv ℝ (phase z) x (direction j) * f x) := by
    simp_rw [phase_deriv, mul_assoc]
    exact hfg.const_mul (z j)
  rw [heightLaplace_eq, heightLaplace_eq]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hdf
    (hi (partialHeight j f) (partialHeight_smooth j hf).continuous (hs.fderiv_apply ℝ _))
    hfg (fun x _ => hd x) (fun x _ => hf.differentiable (by simp) x)
  simp_rw [phase_deriv, mul_assoc, integral_const_mul] at h
  exact h

private theorem heightLaplace_axis (f : V → ℂ) (u : V) :
    heightLaplace f (shiftedHeightParameter 0 u) = heightHat f u := by
  have hs : -shiftedHeightParameter 0 u = shiftedHeightParameter 0 (-u) := by
    ext j
    simp [shiftedHeightParameter]
  have hw : heightWeightedProfile f 0 = f := by ext x; simp [heightWeightedProfile]
  have hh : heightHat f = 𝓕⁻ f := by
    funext t
    rw [Real.fourierInv_eq]
    rfl
  rw [heightLaplace, hs, compactHeightLaplace_shifted_eq_fourier, hw, hh,
    Real.fourierInv_eq_fourier_neg]

private theorem phase_bound (z : Fin n → ℂ) (x : V) {r : ℝ}
    (hx : ∑ j, ‖x j‖ ≤ r) : ‖phase z x‖ ≤ Real.exp (r * ‖fun j => (z j).re‖) := by
  rw [phase, Complex.norm_exp, pairingCLM_apply, Complex.re_sum]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ j, ‖x j‖ * ‖fun k => (z k).re‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
      exact (le_abs_self _).trans (by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k => (z k).re) j) (norm_nonneg _))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem laplace_bound {f : V → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    {r : ℝ} (hr : ∀ x ∈ tsupport f, ∑ j, ‖x j‖ ≤ r) (z : Fin n → ℂ) :
    ‖heightLaplace f z‖ ≤ (∫ x, ‖f x‖) * Real.exp (r * ‖fun j => (z j).re‖) := by
  rw [heightLaplace_eq, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hs).norm.mul_const _)
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport f
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (phase_bound z x (hr x hx)) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem pi_norm_sum (z : Fin n → ℂ) : ‖z‖ ≤ ∑ j, ‖z j‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun j => Finset.single_le_sum (f := fun k => ‖z k‖) (fun k _ => norm_nonneg _)
    (Finset.mem_univ j)

private theorem laplace_rapid {K : Set V} (hK : IsCompact K) {r : ℝ}
    (hr : ∀ x ∈ K, ∑ j, ‖x j‖ ≤ r) (N : ℕ) (f : V → ℂ)
    (hf : ContDiff ℝ ∞ f) (hk : tsupport f ⊆ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : Fin n → ℂ,
      ‖heightLaplace f z‖ * (1 + ‖z‖) ^ N ≤ D * Real.exp (r * ‖fun j => (z j).re‖) := by
  have hs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hk
  induction N generalizing f with
  | zero =>
    have hp : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
    refine ⟨(∫ x, ‖f x‖) + 1, by positivity, fun z => ?_⟩
    rw [pow_zero, mul_one]
    exact (laplace_bound hf.continuous hs (fun x hx => hr x (hk hx)) z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  | succ N ih =>
    obtain ⟨D, hD, hd⟩ := ih f hf hk hs
    have hderiv (j : Fin n) := ih (partialHeight j f) (partialHeight_smooth j hf)
      ((tsupport_fderiv_apply_subset ℝ (direction j)).trans hk) (hs.fderiv_apply ℝ _)
    choose c hc hc' using hderiv
    refine ⟨D + ∑ j, c j, add_pos_of_pos_of_nonneg hD
      (Finset.sum_nonneg fun j _ => (hc j).le), fun z => ?_⟩
    let E := Real.exp (r * ‖fun j => (z j).re‖)
    let L := ‖heightLaplace f z‖ * (1 + ‖z‖) ^ N
    have hL : 0 ≤ L := by unfold L; positivity
    have hj (j : Fin n) : L * ‖z j‖ ≤ c j * E := by
      have H := hc' j z
      rw [laplace_partialHeight j hf hs, norm_neg, norm_mul, mul_assoc, mul_comm ‖z j‖] at H
      exact H
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, add_mul]
    refine add_le_add (hd z) ((mul_le_mul_of_nonneg_left (pi_norm_sum z) hL).trans ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hj j

private theorem type_of_compact (K : Set V) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : V → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K → HasHeightType f r := by
  have hc : Continuous (fun x : V => ∑ j, ‖x j‖) := by fun_prop
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hr (x : V) (hx : x ∈ K) : ∑ j, ‖x j‖ ≤ max 1 R := by
    exact (le_abs_self _).trans ((hR x hx).trans (le_max_right _ _))
  refine ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f hf hk
  have hs : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hk
  refine ⟨?_, heightLaplace_axis f, fun N => laplace_rapid hK hr N f hf hk⟩
  exact (differentiable_compactHeightLaplace hf.continuous hs).comp differentiable_id.neg

theorem heightType (n : ℕ) (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (C : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C] : HeightTypeStatement n B C := by
  refine ⟨type_of_compact, ?_⟩
  intro p q hpq b S hS
  let K := (p.prod q) ⁻¹' (tsupport b.val ×ˢ S)
  have hclosed : Topology.IsClosedEmbedding (p.prod q) :=
    LinearMap.isClosedEmbedding_of_injective (f := (p.prod q).toLinearMap)
      (LinearMap.ker_eq_bot.mpr hpq)
  have hK : IsCompact K := hclosed.isCompact_preimage (b.hasCompactSupport.prod hS)
  obtain ⟨r, hr, ht⟩ := type_of_compact K hK
  refine ⟨K, r, hK, hr, ?_⟩
  intro F hF hm f
  have hf : ContDiff ℝ ∞ f :=
    hF.mul ((contMDiff_iff_contDiff.mp b.contMDiff).comp p.contDiff)
  have hsub : tsupport f ⊆ K := by
    intro x hx
    have hb := tsupport_mul_subset_right (f := F) (g := b.val ∘ p) hx
    have hfx := tsupport_mul_subset_left (f := F) (g := b.val ∘ p) hx
    exact ⟨tsupport_comp_subset_preimage b.val p.continuous hb, hm hfx⟩
  exact ⟨hf, hsub, ht f hf hsub⟩

end Langlands.Stabilization.Local.WeightedReal
