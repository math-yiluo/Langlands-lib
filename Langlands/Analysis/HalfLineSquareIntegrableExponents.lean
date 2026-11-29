import Langlands.Analysis.BoundedExponentialPolynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # Square-integrable exponential polynomials on a positive half-line -/

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Analysis

/-- Forward translation by `h` on continuous complex-valued functions on the real line. -/
def halfLineTranslation (h : ℝ) : Module.End ℂ C(ℝ, ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ
    (⟨fun t => t + h, continuous_id.add continuous_const⟩ : C(ℝ, ℝ))).toLinearMap

@[simp]
theorem halfLineTranslation_apply (h : ℝ) (f : C(ℝ, ℂ)) (t : ℝ) :
    halfLineTranslation h f t = f (t + h) :=
  rfl

private theorem measurePreserving_halfLineTranslation (b h : ℝ) :
    MeasurePreserving (fun t : ℝ => t + h) (volume.restrict (Ioi b))
      (volume.restrict (Ioi (b + h))) := by
  have hpre : (fun t : ℝ => t + h) ⁻¹' Ioi (b + h) = Ioi b := by
    ext t
    exact add_lt_add_iff_right h
  rw [← hpre]
  exact (measurePreserving_add_right volume h).restrict_preimage_emb
    (MeasurableEquiv.addRight h).measurableEmbedding _

private theorem memLp_halfLineTranslation {b h : ℝ} (hh : 0 ≤ h) {f : C(ℝ, ℂ)}
    (hf : MemLp f 2 (volume.restrict (Ioi b))) :
    MemLp (halfLineTranslation h f : ℝ → ℂ) 2 (volume.restrict (Ioi b)) := by
  have hm := hf.mono_measure (Measure.restrict_mono
    (Ioi_subset_Ioi (le_add_of_nonneg_right hh)) le_rfl)
  exact hm.comp_measurePreserving (measurePreserving_halfLineTranslation b h)

private theorem eq_zero_of_halfLine_eigenfunction {b h : ℝ} (hh : 0 < h) {r : ℂ}
    (hr : 1 ≤ ‖r‖) {f : C(ℝ, ℂ)} (hf : MemLp f 2 (volume.restrict (Ioi b)))
    (heq : ∀ x : ℝ, f (x + h) = r * f x) : f = 0 := by
  let w : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  have hcont : Continuous w := f.continuous.norm.pow _
  have hnn : 0 ≤ w := fun x => sq_nonneg _
  have hw : IntegrableOn w (Ioi b) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hstep (a : ℝ) (ha : b ≤ a) : EqOn f 0 (Ioo a (a + h)) := by
    have htail : IntegrableOn w (Ioi a) := hw.mono_set (Ioi_subset_Ioi ha)
    have hinterval : IntegrableOn w (Ioc a (a + h)) := htail.mono_set Ioc_subset_Ioi_self
    have hsplit :=
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hinterval
        (htail.mono_set (Ioi_subset_Ioi (le_add_of_nonneg_right hh.le)))
    rw [Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right hh.le)] at hsplit
    have htranslate : ∫ t in Ioi (a + h), w t = ‖r‖ ^ 2 * ∫ t in Ioi a, w t := by
      rw [← (measurePreserving_halfLineTranslation a h).integral_comp
        (MeasurableEquiv.addRight h).measurableEmbedding w, ← integral_const_mul]
      congr 1
      funext t
      simp [w, heq, mul_pow]
    have htail_le : (∫ t in Ioi a, w t) ≤ ∫ t in Ioi (a + h), w t := by
      rw [htranslate]
      exact le_mul_of_one_le_left (integral_nonneg hnn) (one_le_pow₀ hr)
    have hzero : ∫ t in Ioc a (a + h), w t = 0 :=
      le_antisymm (by linarith) (integral_nonneg hnn)
    have hae := (integral_eq_zero_iff_of_nonneg hnn hinterval).mp hzero
    have hz := Measure.eqOn_Ioc_of_ae_eq volume hae hcont.continuousOn
      continuous_const.continuousOn
    intro t ht
    have hwt := hz ⟨ht.1, ht.2.le⟩
    simpa [w] using hwt
  have hpow (t : ℝ) (n : ℕ) : f (t + n * h) = r ^ n * f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, heq, ih, pow_succ']
      ring
  have hr0 : r ≠ 0 := by
    intro he
    norm_num [he] at hr
  ext t
  obtain ⟨n, hn⟩ := exists_nat_gt ((b + h - t) / h)
  have hfar : b + h < t + (n : ℝ) * h := by
    have := (div_lt_iff₀ hh).mp hn
    linarith
  let a := t + (n : ℝ) * h - h / 2
  have ht : t + (n : ℝ) * h ∈ Ioo a (a + h) := by
    dsimp [a]
    constructor <;> linarith
  have hzt := hstep a (by dsimp [a]; linarith) ht
  rw [hpow] at hzt
  exact (mul_eq_zero.mp hzt).resolve_left (pow_ne_zero _ hr0)

/-- A nonzero continuous generalized eigenfunction of forward translation that is in `L²`
on a positive half-line has eigenvalue of norm strictly below one. -/
theorem norm_lt_one_of_memLp_halfLine_genEigenspace {b h : ℝ} (hh : 0 < h) {r : ℂ}
    {f : C(ℝ, ℂ)} (hf : MemLp f 2 (volume.restrict (Ioi b)))
    (he : f ∈ (halfLineTranslation h).genEigenspace r ⊤) (hne : f ≠ 0) : ‖r‖ < 1 := by
  by_contra! hr
  apply hne
  obtain ⟨n, hn⟩ := Module.End.mem_genEigenspace_top.mp he
  let D := halfLineTranslation h - r • 1
  change (D ^ n) f = 0 at hn
  clear he hne
  induction n generalizing f with
  | zero => simpa using hn
  | succ n ih =>
    have hDf : MemLp (D f : ℝ → ℂ) 2 (volume.restrict (Ioi b)) :=
      (memLp_halfLineTranslation hh.le hf).sub (hf.const_smul r)
    have hkill : (D ^ n) (D f) = 0 := by
      simpa only [pow_succ, Module.End.mul_apply] using hn
    have hzero := ih hDf hkill
    apply eq_zero_of_halfLine_eigenfunction hh hr hf
    intro t
    have ht := DFunLike.congr_fun hzero t
    change f (t + h) - r * f t = 0 at ht
    exact sub_eq_zero.mp ht

private def halfLineL2 (b : ℝ) : Submodule ℂ C(ℝ, ℂ) where
  carrier := {f | MemLp f 2 (volume.restrict (Ioi b))}
  zero_mem' := by simp
  add_mem' := fun hf hg => MemLp.add hf hg
  smul_mem' := fun r _ hf => MemLp.const_smul hf r

/-- If a finite sum of continuous generalized eigenfunctions with distinct forward
translation eigenvalues belongs to `L²` on a positive half-line, so does each summand. -/
theorem memLp_of_sum_halfLine_genEigenspace {ι : Type*} {b h : ℝ} (hh : 0 ≤ h)
    (s : Finset ι) (r : ι → ℂ) (hr : Set.InjOn r ↑s) (f : ι → C(ℝ, ℂ))
    (hf : ∀ i ∈ s, f i ∈ (halfLineTranslation h).genEigenspace (r i) ⊤)
    (hs : MemLp (⇑(∑ i ∈ s, f i)) 2 (volume.restrict (Ioi b))) :
    ∀ i ∈ s, MemLp (f i) 2 (volume.restrict (Ioi b)) := by
  let W := halfLineL2 b
  let T := halfLineTranslation h
  let Q : Module.End ℂ (C(ℝ, ℂ) ⧸ W) :=
    W.mapQ W T (fun _ hw => memLp_halfLineTranslation hh hw)
  have hinter : Q.comp W.mkQ = W.mkQ.comp T := Submodule.mapQ_mkQ W W T
  have hmem (i : ι) (hi : i ∈ s) : W.mkQ (f i) ∈ Q.genEigenspace (r i) ⊤ :=
    Module.End.mapsTo_genEigenspace_of_comp W.mkQ hinter _ _ (hf i hi)
  have hsum : ∑ i ∈ s, W.mkQ (f i) = 0 := by
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hs
  have hind :
      iSupIndep (fun i : s => Q.genEigenspace (r i) ⊤) :=
    (Q.independent_genEigenspace ⊤).comp
      (fun i j hij => Subtype.ext (hr i.property j.property hij))
  have htyped : ∑ i : s, W.mkQ (f i) = 0 := by
    rw [Finset.sum_coe_sort s (fun i => W.mkQ (f i))]
    exact hsum
  intro i hi
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
      Finset.univ (fun i : s => W.mkQ (f i)) (fun i _ => hmem i i.property) htyped
      ⟨i, hi⟩ (Finset.mem_univ _)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
  exact hzero

private def exponentialTerm (z : ℂ) (p : ℂ[X]) : C(ℝ, ℂ) :=
  ⟨fun t => Complex.exp ((t : ℂ) * z) * p.eval (t : ℂ),
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      (p.continuous.comp Complex.continuous_ofReal)⟩

@[simp]
private theorem exponentialTerm_zero (z : ℂ) : exponentialTerm z 0 = 0 := by
  ext t
  simp [exponentialTerm]

private theorem polynomial_eq_zero_of_exponentialTerm_eq_zero {z : ℂ} {p : ℂ[X]}
    (hp : exponentialTerm z p = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro _ ⟨t, rfl⟩
  have ht := DFunLike.congr_fun hp t
  change Complex.exp ((t : ℂ) * z) * p.eval (t : ℂ) = 0 at ht
  exact (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)

private theorem exponentialTerm_mem_genEigenspace (h : ℝ) (z : ℂ) (p : ℂ[X]) :
    exponentialTerm z p ∈
      (halfLineTranslation h).genEigenspace (Complex.exp ((h : ℂ) * z)) ⊤ := by
  let r := Complex.exp ((h : ℂ) * z)
  let D := halfLineTranslation h - r • 1
  have hd (q : ℂ[X]) :
      D (exponentialTerm z q) = exponentialTerm z (C r * (taylor (h : ℂ) q - q)) := by
    ext t
    change Complex.exp (((t + h : ℝ) : ℂ) * z) * q.eval (↑(t + h)) -
      r * (Complex.exp ((t : ℂ) * z) * q.eval (t : ℂ)) =
      Complex.exp ((t : ℂ) * z) * (C r * (taylor (h : ℂ) q - q)).eval (t : ℂ)
    simp only [Complex.ofReal_add, add_mul, Complex.exp_add, eval_mul, eval_C, eval_sub,
      taylor_eval]
    dsimp only [r]
    ring
  have hnil (n : ℕ) (q : ℂ[X]) (hq : q.natDegree < n) : (D ^ n) (exponentialTerm z q) = 0 := by
    induction n generalizing q with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, hd]
      by_cases hdiff : taylor (h : ℂ) q - q = 0
      · rw [hdiff, mul_zero, exponentialTerm_zero, map_zero]
      · have hq0 : q ≠ 0 := by
          rintro rfl
          exact hdiff (by simp)
        have hlt := degree_sub_lt_left (degree_taylor q (h : ℂ))
          (mt (taylor_eq_zero (h : ℂ) q).1 hq0) (leadingCoeff_taylor (h : ℂ) q)
        rw [degree_taylor] at hlt
        apply ih
        exact (natDegree_C_mul_le r _).trans_lt
          ((natDegree_lt_natDegree hdiff hlt).trans_le (Nat.le_of_lt_succ hq))
  exact Module.End.mem_genEigenspace_top.mpr ⟨p.natDegree + 1, hnil _ _ (Nat.lt_succ_self _)⟩

/-- A finite exponential polynomial is square integrable on a half-line only if every
nonzero term has an exponent of strictly negative real part. The exponents are distinct
on the index set. -/
def HalfLineSquareIntegrableExponentsStatement : Prop :=
  ∀ {ι : Type} (s : Finset ι) (z : ι → ℂ) (p : ι → ℂ[X]) (b : ℝ),
    Set.InjOn z ↑s → MemLp (expPolynomial s z p) 2 (volume.restrict (Ioi b)) →
      ∀ i ∈ s, p i ≠ 0 → (z i).re < 0

theorem halfLineSquareIntegrableExponents : HalfLineSquareIntegrableExponentsStatement := by
  intro ι s z p b hz hs
  let B := 1 + ∑ i ∈ s, |(z i).im|
  have hB (i : ι) (hi : i ∈ s) : |(z i).im| < B := by
    have hsum := Finset.single_le_sum (f := fun j => |(z j).im|)
      (fun j _ => abs_nonneg _) hi
    dsimp [B]
    linarith
  have hB0 : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ i ∈ s, |(z i).im| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  let h := Real.pi / B
  have hh : 0 < h := div_pos Real.pi_pos hB0
  let r (i : ι) := Complex.exp ((h : ℂ) * z i)
  have harg (i : ι) (hi : i ∈ s) : |((h : ℂ) * z i).im| < Real.pi := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos hh]
    calc
      h * |(z i).im| < h * B := mul_lt_mul_of_pos_left (hB i hi) hh
      _ = Real.pi := div_mul_cancel₀ _ hB0.ne'
  have hr : Set.InjOn r ↑s := by
    intro i hi j hj hij
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp (harg i hi)
    obtain ⟨hj₁, hj₂⟩ := abs_lt.mp (harg j hj)
    exact hz hi hj ((mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'))
      (Complex.exp_inj_of_neg_pi_lt_of_le_pi hi₁ hi₂.le hj₁ hj₂.le hij))
  let f (i : ι) := exponentialTerm (z i) (p i)
  have hsum : (⇑(∑ i ∈ s, f i)) = expPolynomial s z p := by
    funext t
    simp [f, expPolynomial, exponentialTerm, ContinuousMap.coe_sum]
  have hLp := memLp_of_sum_halfLine_genEigenspace hh.le s r hr f
    (fun i _ => exponentialTerm_mem_genEigenspace h (z i) (p i)) (hsum.symm ▸ hs)
  intro i hi hpi
  have hlt := norm_lt_one_of_memLp_halfLine_genEigenspace hh (hLp i hi)
    (exponentialTerm_mem_genEigenspace h (z i) (p i))
    (fun he => hpi (polynomial_eq_zero_of_exponentialTerm_eq_zero he))
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hlt
  exact neg_of_mul_neg_right hlt hh.le

end Langlands.Analysis
