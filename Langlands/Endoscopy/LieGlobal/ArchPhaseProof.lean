import Langlands.Endoscopy.LieGlobal.ArchPhase
import Langlands.Automorphic.CuspidalWhittaker.MixedTraceFormula
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Positivity from conjugate factors of a split quadratic phase -/

noncomputable section
open NumberField MeasureTheory
open scoped Classical FourierTransform ComplexConjugate ContDiff

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal.EqualAnalytic
open Automorphic.CuspidalWhittaker HarmonicAnalysis

universe u v w

section Split

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tensorIntegral (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : X ≃L[ℝ] E × E) (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f g : E → ℂ,
      ∫ x, f (e x).1 * conj (g (e x).2) ∂μ =
        (c : ℂ) * ((∫ x, f x ∂ν) * conj (∫ x, g x ∂ν)) := by
  let := FiniteDimensional.proper ℝ E
  let := e.isAddHaarMeasure_map μ
  let c := (μ.map e).addHaarScalarFactor (ν.prod ν)
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨c, hc, fun f g => ?_⟩
  have hmap : μ.map e = c • ν.prod ν := Measure.isAddLeftInvariant_eq_smul _ _
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← he.integral_map (fun p => f p.1 * conj (g p.2)), hmap,
    integral_smul_nnreal_measure, integral_prod_mul f (fun x => conj (g x)), integral_conj]
  exact Complex.real_smul

private theorem conjugateTest {k : Type u} [Field k] (μ : Measure X) [μ.IsAddHaarMeasure]
    (χ : k → X → X → ℂ) (e : X ≃L[ℝ] E × E) (D : E → E → ℂ) (q : E → ℂ)
    (hq : ContDiff ℝ ∞ q) (hn : ∀ x, q x ≠ 0)
    (hχ : ∀ x y, χ 1 x y = D (e x).1 (e y).1 * conj (D (e x).2 (e y).2))
    (hQ : ∀ x, χ (2 : k)⁻¹ x x = q (e x).1 * conj (q (e x).2)) :
    ∃ (g : SchwartzMap X ℂ) (r s : ℝ), 0 < r ∧ 0 ≤ s ∧
      inversePhaseIntegral μ χ g = (r : ℂ) ∧ phaseResponse μ χ g = (s : ℂ) := by
  let := FiniteDimensional.proper ℝ E
  let ν := (Measure.addHaar : Measure E)
  obtain ⟨c, hc, hprod⟩ := tensorIntegral μ e ν
  obtain ⟨u, -, hu, hd, hu', hu0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (s := Set.univ) (x := (0 : E)) Filter.univ_mem
  have hp : 0 < ∫ x, u x ∂ν := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hu) (fun x => (hu' ⟨x, rfl⟩).1)
    (hu0.trans_ne one_ne_zero)
  let f := fun x => (u x : ℂ) * q x
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp hd).mul hq
  let g : X → ℂ := fun x => f (e x).1 * conj (f (e x).2)
  have hg : ContDiff ℝ ∞ g := (hf.comp e.contDiff.fst).mul
    (Complex.conjCLE.contDiff.comp (hf.comp e.contDiff.snd))
  have hg' : HasCompactSupport g := by
    suffices h : HasCompactSupport (fun p : E × E => f p.1 * conj (f p.2)) from
      h.comp_homeomorph e.toHomeomorph
    apply HasCompactSupport.of_support_subset_isCompact (hu.prod hu)
    intro p h
    change f p.1 * conj (f p.2) ≠ 0 at h
    exact ⟨subset_tsupport u (show u p.1 ≠ 0 from fun hz => h (by simp [f, hz])),
      subset_tsupport u (show u p.2 ≠ 0 from fun hz => h (by simp [f, hz]))⟩
  let F := bicharacterFourier ν D f
  have hF (x : X) : bicharacterFourier μ (χ 1) g x =
      (c : ℂ) * (F (e x).1 * conj (F (e x).2)) := by
    refine Eq.trans ?_ (hprod (fun y => D (e x).1 y * f y) (fun y => D (e x).2 y * f y))
    apply integral_congr_ae
    filter_upwards with y
    dsimp [g]
    rw [hχ, map_mul (starRingEnd ℂ) (D _ _)]
    ring
  let a := ∫ x, F x * q x ∂ν
  refine ⟨hg'.toSchwartzMap hg, c * (∫ x, u x ∂ν) ^ 2, c * (c * Complex.normSq a),
    by positivity, mul_nonneg hc.le (mul_nonneg hc.le (Complex.normSq_nonneg _)), ?_, ?_⟩
  · change ∫ x, g x * (χ (2 : k)⁻¹ x x)⁻¹ ∂μ = _
    have h (x : X) : g x * (χ (2 : k)⁻¹ x x)⁻¹ =
        (u (e x).1 : ℂ) * conj (u (e x).2 : ℂ) := by
      rw [hQ]
      dsimp [g, f]
      rw [map_mul, mul_inv]
      have hn' : conj (q (e x).2) ≠ 0 := (map_ne_zero _).mpr (hn _)
      field_simp [hn, hn']
    simp_rw [h]
    rw [hprod (fun y => (u y : ℂ)) (fun y => (u y : ℂ)), integral_complex_ofReal,
      Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, sq]
  · change ∫ x, bicharacterFourier μ (χ 1) g x * χ (2 : k)⁻¹ x x ∂μ = _
    have h (x : X) : bicharacterFourier μ (χ 1) g x * χ (2 : k)⁻¹ x x =
        (c : ℂ) * ((F (e x).1 * q (e x).1) * conj (F (e x).2 * q (e x).2)) := by
      rw [hF, hQ, map_mul]
      ring
    simp_rw [h]
    rw [integral_const_mul, hprod (fun y => F y * q y) (fun y => F y * q y), Complex.mul_conj]
    simp only [Complex.ofReal_mul, a]

end Split

open NumberField.InfinitePlace NumberField.mixedEmbedding

variable {k : Type u} [Field k] [NumberField k] [IsTotallyComplex k] {n : ℕ}

private abbrev CPlace (k : Type u) [Field k] := {w : NumberField.InfinitePlace k // IsComplex w}
private abbrev RRows (k : Type u) [Field k] (n : ℕ) := Fin n → CPlace k → ℝ

private theorem noReal (k : Type u) [Field k] [IsTotallyComplex k] :
    IsEmpty {w : NumberField.InfinitePlace k // IsReal w} :=
  ⟨fun w => not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.prop⟩

private def realCoordinates (s : Fin n → CPlace k → ℂ) (hs : ∀ i w, s i w ≠ 0) :
    ArchRow k n ≃L[ℝ] RRows k n × RRows k n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (fun i w => (s i w * (x i).2 w).re,
                       fun i w => (s i w * (x i).2 w).im)
    map_add' := by
      intro x y
      apply Prod.ext <;> funext i w <;> simp [mul_add]
    map_smul' := by
      intro a x
      apply Prod.ext <;> funext i w <;> simp <;> ring
    invFun := fun p i => (0, fun w =>
      ((p.1 i w : ℂ) + (p.2 i w : ℂ) * Complex.I) / s i w)
    left_inv := by
      intro x
      funext i
      apply Prod.ext
      · let := noReal k
        exact Subsingleton.elim _ _
      · funext w
        exact (congrArg (· / s i w) (Complex.re_add_im (s i w * (x i).2 w))).trans
          (mul_div_cancel_left₀ _ (hs i w))
    right_inv := by
      intro p
      apply Prod.ext <;> funext i w <;> simp only [mul_div_cancel₀ _ (hs i w)] <;> simp }

omit [IsTotallyComplex k] in
private def realPhase (r : ℝ) (x y : RRows k n) : ℂ :=
  𝐞 (∑ w, ∑ i, 2 * r * (x i w * y i w))

omit [IsTotallyComplex k] in
private theorem realPhase_smooth (r : ℝ) :
    ContDiff ℝ ∞ (fun x : RRows k n => realPhase r x x) := by
  simp only [realPhase, Real.fourierChar_apply]
  have h : ContDiff ℝ ∞ (fun x : RRows k n => 2 * Real.pi * ∑ w, ∑ i, 2 * r * (x i w * x i w)) := by
    fun_prop
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const)

private theorem splitPhase (B : RationalGL k n) (d : Fin n → k) (hB : B.val = Matrix.diagonal d)
    (b : k) (s : Fin n → CPlace k → ℂ) (hs : ∀ i w, s i w ≠ 0)
    (hsq : ∀ i w, s i w ^ 2 = w.val.embedding (b * d i))
    (t : k) (r : ℝ) (ht : ∀ w : CPlace k, w.val.embedding t = (r : ℂ))
    (x y : ArchRow k n) :
    archGramCharacter B b t x y =
      realPhase r (realCoordinates s hs x).1 (realCoordinates s hs y).1 *
        conj (realPhase r (realCoordinates s hs x).2 (realCoordinates s hs y).2) := by
  let := noReal k
  have hgram : gramValue B (mixedEmbedding k) x y =
      ∑ i, y i * (x i * mixedEmbedding k (d i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [hB]
    · intro j _ hji
      simp [hB, Matrix.diagonal_apply_ne _ hji]
    · simp
  unfold archGramCharacter realPhase
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, mixedTrace_apply, hgram]
  congr 2
  rw [Finset.sum_of_isEmpty, zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Prod.snd_mul, Prod.snd_sum, Pi.mul_apply, Finset.sum_apply,
    mixedEmbedding_apply_isComplex, ht, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : w.val.embedding b * ((r : ℂ) * ((y i).2 w * ((x i).2 w * w.val.embedding (d i)))) =
      (r : ℂ) * ((s i w * (x i).2 w) * (s i w * (y i).2 w)) := by
    have h := hsq i w
    rw [map_mul] at h
    linear_combination -((r : ℂ) * (x i).2 w * (y i).2 w) * h
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
  change 2 * (r * (_ - _)) = 2 * r * ((s i w * (x i).2 w).re * (s i w * (y i).2 w).re) -
    2 * r * ((s i w * (x i).2 w).im * (s i w * (y i).2 w).im)
  ring

/-- Archimedean sign test in rational diagonal coordinates. -/
theorem archPhase : ArchPhaseStatement.{u} := by
  intro k _ _ _ n B d hB b hb
  have hd : IsUnit d := Matrix.isUnit_diagonal.mp (hB ▸ B.isUnit)
  choose s hsq using fun (i : Fin n) (w : CPlace k) =>
    IsAlgClosed.exists_pow_nat_eq (w.val.embedding (b * d i)) (show 0 < 2 by decide)
  have hs (i : Fin n) (w : CPlace k) : s i w ≠ 0 := by
    intro hz
    have hu := (map_ne_zero w.val.embedding).mpr (mul_ne_zero hb (hd.apply i).ne_zero)
    exact hu (by rw [← hsq, hz, zero_pow (by decide : 2 ≠ 0)])
  apply conjugateTest volume (archGramCharacter B b) (realCoordinates s hs)
    (realPhase 1) (fun x => realPhase (2 : ℝ)⁻¹ x x) (realPhase_smooth _)
  · intro x
    rw [realPhase, Real.fourierChar_apply]
    exact Complex.exp_ne_zero _
  · exact splitPhase B d hB b s hs hsq 1 1 (by simp)
  · exact fun x => splitPhase B d hB b s hs hsq (2 : k)⁻¹ (2 : ℝ)⁻¹
      (by intro w; simp [map_ofNat]) x x

end Langlands.Endoscopy.LieGlobal
