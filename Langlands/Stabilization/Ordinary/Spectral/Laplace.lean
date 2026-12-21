import Langlands.Stabilization.Ordinary.Spectral.OrbitPeak
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Fourier–Laplace transforms for archimedean multipliers -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate ContDiff Convolution Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Fourier–Laplace transform with positive exponent, using Euclidean volume. -/
def laplace (f : V → ℂ) (z : V →L[ℝ] ℂ) : ℂ :=
  ∫ v, Complex.exp (z v) * f v

variable {f g : V → ℂ} {z : V →L[ℝ] ℂ}

theorem laplace_integrable (hf : Continuous f) (hc : HasCompactSupport f) (z : V →L[ℝ] ℂ) :
    Integrable (fun v => Complex.exp (z v) * f v) :=
  (z.continuous.cexp.mul hf).integrable_of_hasCompactSupport
    (hc.mul_left (f := fun v => Complex.exp (z v)))

theorem laplace_translate (f : V → ℂ) (z : V →L[ℝ] ℂ) (u : V) :
    laplace (fun v => f (v - u)) z = laplace f z * Complex.exp (z u) := by
  unfold laplace
  rw [← integral_add_right_eq_self (fun v => Complex.exp (z v) * f (v - u)) u,
    ← integral_mul_const]
  simp only [add_sub_cancel_right, map_add, Complex.exp_add, mul_right_comm]

theorem laplace_comp (f : V → ℂ) (r : V ≃ₗᵢ[ℝ] V) {z z' : V →L[ℝ] ℂ}
    (h : ∀ v, z' (r v) = z v) : laplace (f ∘ r) z = laplace f z' := by
  unfold laplace
  rw [← r.measurePreserving.integral_comp r.toHomeomorph.measurableEmbedding
    (fun v => Complex.exp (z' v) * f v)]
  simp only [h, Function.comp_apply]

theorem laplace_conj (f : V → ℂ) {z z' : V →L[ℝ] ℂ}
    (h : ∀ v, z' v = -conj (z v)) :
    laplace (fun v => conj (f (-v))) z = conj (laplace f z') := by
  unfold laplace
  let r := LinearIsometryEquiv.neg ℝ (E := V)
  rw [← integral_conj, ← r.measurePreserving.integral_comp r.toHomeomorph.measurableEmbedding
    (fun v => Complex.exp (z v) * conj (f (-v)))]
  simp [r, h, ← Complex.exp_conj]

theorem laplace_convolution (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) (z : V →L[ℝ] ℂ) :
    laplace (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) z = laplace f z * laplace g z := by
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
    (laplace_integrable hf hc z) (laplace_integrable hg hd z))
  unfold laplace
  apply integral_congr_ae
  filter_upwards with v
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [map_sub, mul_mul_mul_comm (Complex.exp (z u)), ← Complex.exp_add, add_sub_cancel]

/-- A smooth test of compact support with prescribed transform value one at `z`. -/
theorem exists_laplace_one (z : V →L[ℝ] ℂ) :
    ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ laplace f z = 1 := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  let u (v : V) : ℂ := b.normed volume v
  have hu : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ := volume))
  have hc : HasCompactSupport u :=
    (b.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofReal) (by simp)
  refine ⟨fun v => Complex.exp (-z v) * u v,
    (Complex.contDiff_exp.comp z.contDiff.neg).mul hu,
    hc.mul_left (f := fun v => Complex.exp (-z v)), ?_⟩
  simp only [laplace, u, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul, integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]

/-- The image of the smooth compactly supported tests on a family of parameters. -/
def transforms (ℓ : X → V →L[ℝ] ℂ) : Submodule ℂ (X → ℂ) where
  carrier := {a | ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ x, a x = laplace f (ℓ x)}
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by simp [laplace]⟩
  add_mem' := by
    rintro a b ⟨f, hf, hc, ha⟩ ⟨g, hg, hd, hb⟩
    refine ⟨f + g, hf.add hg, hc.add hd, fun x => ?_⟩
    simp only [Pi.add_apply, ha, hb, laplace, mul_add]
    exact (integral_add (laplace_integrable hf.continuous hc _)
      (laplace_integrable hg.continuous hd _)).symm
  smul_mem' := by
    rintro c a ⟨f, hf, hc, ha⟩
    refine ⟨fun v => c * f v, contDiff_const.mul hf,
      hc.mul_left (f := fun _ => c), fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ha, laplace, mul_left_comm _ c,
      integral_const_mul]

variable {ℓ : X → V →L[ℝ] ℂ}

theorem transforms_mul {a b : X → ℂ} (ha : a ∈ transforms ℓ) (hb : b ∈ transforms ℓ) :
    a * b ∈ transforms ℓ := by
  obtain ⟨f, hf, hc, ha⟩ := ha
  obtain ⟨g, hg, hd, hb⟩ := hb
  refine ⟨f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g,
    hd.contDiff_convolution_right _ hf.continuous.locallyIntegrable hg,
    hc.convolution _ hd, fun x => ?_⟩
  rw [Pi.mul_apply, ha, hb, laplace_convolution hf.continuous hc hg.continuous hd]

theorem transforms_bounded {r : ℝ} (hr : ∀ x v, (ℓ x v).re ≤ r * ‖v‖)
    {a : X → ℂ} (ha : a ∈ transforms ℓ) : ∃ B : ℝ, ∀ x, ‖a x‖ ≤ B := by
  obtain ⟨f, hf, hc, ha⟩ := ha
  have hi : Integrable (fun v => Real.exp (r * ‖v‖) * ‖f v‖) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul continuous_norm).rexp.mul hf.continuous.norm
    · exact (hc.comp_left (g := norm) norm_zero).mul_left (f := fun v => Real.exp (r * ‖v‖))
  refine ⟨∫ v, Real.exp (r * ‖v‖) * ‖f v‖, fun x => ?_⟩
  rw [ha]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with v
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hr x v)) (norm_nonneg _)

section Symmetry

variable (W : Type*) [Group W] [Fintype W] [MulAction W X]

/-- Invariance is imposed on the restriction of the transform to the parameters. -/
def invariantTransforms (ℓ : X → V →L[ℝ] ℂ) : Submodule ℂ (X → ℂ) where
  carrier := {a | a ∈ transforms ℓ ∧ ∀ (w : W) x, a (w • x) = a x}
  zero_mem' := ⟨(transforms ℓ).zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, h⟩ ⟨hb, h'⟩
    exact ⟨(transforms ℓ).add_mem ha hb, fun w x => by simp only [Pi.add_apply, h, h']⟩
  smul_mem' := by
    rintro c a ⟨ha, h⟩
    exact ⟨(transforms ℓ).smul_mem c ha, fun w x => by simp only [Pi.smul_apply, h]⟩

variable {W}
  (ρ : W → V ≃ₗᵢ[ℝ] V)
  (heq : ∀ w x v, ℓ (w • x) (ρ w v) = ℓ x v)

private def symmSum (f : V → ℂ) : V → ℂ := ∑ w : W, f ∘ ρ w

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Group W] in
private theorem symmSum_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (symmSum ρ f) := by
  simpa only [symmSum, ← Finset.sum_apply] using ContDiff.sum (s := Finset.univ)
    (f := fun w => f ∘ ρ w) (fun w _ => hf.comp (ρ w).toContinuousLinearEquiv.contDiff)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Group W] in
private theorem symmSum_compact (hc : HasCompactSupport f) :
    HasCompactSupport (symmSum ρ f) :=
  HasCompactSupport.finset_sum (f := fun w => f ∘ ρ w)
    (fun w _ => hc.comp_homeomorph (ρ w).toHomeomorph)

include heq in
private theorem laplace_symmSum (hf : Continuous f) (hc : HasCompactSupport f) (x : X) :
    laplace (symmSum ρ f) (ℓ x) = ∑ w : W, laplace f (ℓ (w • x)) := by
  have hi (w : W) (_ : w ∈ Finset.univ) :
      Integrable (fun v => Complex.exp (ℓ x v) * (f ∘ ρ w) v) :=
    laplace_integrable (hf.comp (ρ w).continuous)
      (hc.comp_homeomorph (ρ w).toHomeomorph) _
  unfold laplace symmSum
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl (fun w _ => laplace_comp f (ρ w) (heq w x))

include heq in
private theorem translates_mem (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : V) :
    (fun x => ∑ w : W, laplace f (ℓ (w • x)) * Complex.exp (ℓ (w • x) v)) ∈
      invariantTransforms W ℓ := by
  let g (t : V) := f (t - v)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.sub contDiff_const)
  have hd : HasCompactSupport g := by
    simp only [g, sub_eq_add_neg]
    exact hc.comp_homeomorph (Homeomorph.addRight (-v))
  refine ⟨⟨symmSum ρ g, symmSum_smooth ρ hg, symmSum_compact ρ hd, fun x => ?_⟩,
    fun w x => ?_⟩
  · rw [laplace_symmSum ρ heq hg.continuous hd]
    simp only [g, laplace_translate]
  · exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun u => by simp [mul_smul])

omit [Fintype W] in
private theorem invariant_conj
    (hh : ∀ x, ∃ w : W, ∀ v, ℓ (w • x) v = -conj (ℓ x v))
    (a : X → ℂ) (ha : a ∈ invariantTransforms W ℓ) :
    (fun x => conj (a x)) ∈ invariantTransforms W ℓ := by
  obtain ⟨⟨f, hf, hc, ha⟩, hi⟩ := ha
  refine ⟨⟨fun v => conj (f (-v)), Complex.conjCLE.contDiff.comp (hf.comp contDiff_id.neg),
    (hc.comp_homeomorph (Homeomorph.neg V)).comp_left (map_zero (conj : ℂ →+* ℂ)),
    fun x => ?_⟩, fun w x => congrArg (conj : ℂ →+* ℂ) (hi w x)⟩
  obtain ⟨w, hw⟩ := hh x
  rw [laplace_conj f hw, ← ha, hi]

include heq in
/-- A smooth, compactly supported, invariant test peaking at one Hermitian orbit.
The finite group acts by isometries on the test variables and contragrediently
on the family of parameters, which has uniformly bounded real parts. -/
theorem exists_laplace_peak
    (hρ : ∀ a b v, ρ (a * b) v = ρ a (ρ b v))
    (hinj : Function.Injective ℓ)
    (hh : ∀ x, ∃ w : W, ∀ v, ℓ (w • x) v = -conj (ℓ x v))
    {r : ℝ} (hr : ∀ x v, (ℓ x v).re ≤ r * ‖v‖) (ν : X) :
    ∃ f : V → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ w v, f (ρ w v) = f v) ∧ ∃ β : X → ℝ,
        (∀ x, laplace f (ℓ x) = (β x : ℂ)) ∧ (∀ x, β x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, β x = 1 ↔ ∃ w : W, w • x = ν) := by
  classical
  let e := Module.finBasis ℝ V
  have hsep (x y : X) (h : ∀ j, ℓ x (e j) = ℓ y (e j)) : x = y := by
    apply hinj
    exact ContinuousLinearMap.coe_injective (e.ext h)
  have hm (a : X → ℂ) (ha : a ∈ invariantTransforms W ℓ) (b : X → ℂ)
      (hb : b ∈ invariantTransforms W ℓ) : a * b ∈ invariantTransforms W ℓ := by
    obtain ⟨ha, h⟩ := ha
    obtain ⟨hb, h'⟩ := hb
    exact ⟨transforms_mul ha hb, fun w x => by simp only [Pi.mul_apply, h, h']⟩
  obtain ⟨f, hf, hc, hν⟩ := exists_laplace_one (ℓ ν)
  obtain ⟨β, hβ, hb, ht⟩ := exists_orbit_peak W (invariantTransforms W ℓ) hm
    (invariant_conj hh) (fun _ h => transforms_bounded hr h.1)
    (fun x => (ℓ x).toLinearMap) e hsep (fun x => laplace f (ℓ x))
    (translates_mem ρ heq hf hc) ν (by simp [hν])
  obtain ⟨⟨g, hg, hd, hβ⟩, hi⟩ := hβ
  let c := (Fintype.card W : ℂ)⁻¹
  refine ⟨fun v => c * symmSum ρ g v, contDiff_const.mul (symmSum_smooth ρ hg),
    (symmSum_compact ρ hd).mul_left (f := fun _ => c), ?_, β, ?_, hb, ht⟩
  · intro w v
    simp only [symmSum, Finset.sum_apply, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun u => by simp [hρ])
  · intro x
    have hsc : laplace (fun v => c * symmSum ρ g v) (ℓ x) =
        c * laplace (symmSum ρ g) (ℓ x) := by
      simp only [laplace, mul_left_comm _ c, integral_const_mul]
    rw [hsc, laplace_symmSum ρ heq hg.continuous hd]
    simp only [← hβ, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

end Symmetry

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
