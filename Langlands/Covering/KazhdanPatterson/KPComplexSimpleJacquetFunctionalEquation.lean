import Langlands.Covering.KazhdanPatterson.KPComplexSimpleLineFamily
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquationStatement
import Langlands.Global.RankinSelberg.ComplexLocalEqualHolomorphy

/-!
# The functional equation of the Jacquet integral of `GL_r(ℂ)` for a simple reflection

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.SimpleFunctionalEquation

open Langlands.GeneralLinear
open Langlands.Archimedean
open Langlands.KazhdanPatterson.SimpleStages
open Langlands.KazhdanPatterson.SimpleContinuation
open Langlands.KazhdanPatterson.SimpleIntegrability
open Langlands.KazhdanPatterson.SimpleLineFamily
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open Langlands.LocalFactor.ComplexTate (traceChar)
open Langlands.Archimedean.ComplexSwapJacquet (chart chart_val ne_of_val_eq_succ lt_of_val_eq_succ
  contDiff_transvection)

variable {r : ℕ} {i j : Fin r}

/-! ## The continuation as one integral over the product -/

instance sigmaFinite_kpComplexCoordinateMeasure (ι : Type) [Fintype ι] :
    SigmaFinite (kpComplexCoordinateMeasure ι) := by
  have : Measure.IsAddHaarMeasure complexStandardMeasure.measure := complexStandardMeasure.isAddHaar
  unfold kpComplexCoordinateMeasure
  infer_instance

/-- The weight `ē(∑ₚ X_{p,p+1}) ē(y)` of the continuation integrand at `(X, y)`. -/
def weight (i j : Fin r) (q : (InversionRoot (cofactor i j) → ℂ) × ℂ) : ℂ :=
  traceChar (-(∑ p : InversionRoot (cofactor i j),
      if (p.1.2 : ℕ) = p.1.1 + 1 then q.1 p else 0)) * traceChar (-q.2)

theorem norm_weight (q : (InversionRoot (cofactor i j) → ℂ) × ℂ) : ‖weight i j q‖ = 1 := by
  rw [weight, norm_mul, ComplexRegularizedTate.norm_traceChar,
    ComplexRegularizedTate.norm_traceChar, one_mul]

theorem continuous_weight : Continuous (weight (r := r) i j) := by
  refine (ComplexRegularizedTate.continuous_traceChar.comp ?_).mul
    (ComplexRegularizedTate.continuous_traceChar.comp continuous_snd.neg)
  refine (continuous_finsetSum _ fun p _ => ?_).neg
  by_cases h : (p.1.2 : ℕ) = p.1.1 + 1
  · simp only [h, ↓reduceIte]
    exact (continuous_apply p).comp continuous_fst
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- If the derivative `chartDeriv` is integrable on the product of the stage coordinates, the
continuation is one integral over the product. -/
theorem continuation_eq_integral_prod (hj : (j : ℕ) = i + 1)
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hint : Integrable (fun q : (InversionRoot (cofactor i j) → ℂ) × ℂ =>
        chartDeriv hj h (stagePoint i j q.1) q.2)
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure)) :
    continuation hj h = (4 * (Real.pi : ℂ) * I)⁻¹ *
      ∫ q, weight i j q * chartDeriv hj h (stagePoint i j q.1) q.2
        ∂(kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
          complexStandardMeasure.measure := by
  have hW := hint.bdd_mul (c := 1) continuous_weight.aestronglyMeasurable
    (Eventually.of_forall fun q => (norm_weight q).le)
  rw [continuation, integral_prod _ hW]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [stageIntegrand, conj_complexStandardCharacter, weight, stagePoint]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

/-! ## The derivative along a line of spherical twists -/

theorem contDiff_chart_mul (hj : (j : ℕ) = i + 1) (g : Langlands.GeneralLinear r ℂ) :
    ContDiff ℝ ∞ fun w => ((chart i j hj w * g : Langlands.GeneralLinear r ℂ) :
      Matrix (Fin r) (Fin r) ℂ) := by
  have hT : ContDiff ℝ ∞ fun w => (chart i j hj w : Matrix (Fin r) (Fin r) ℂ) :=
    contDiff_const.mul (contDiff_transvection i j)
  simp only [Units.val_mul]
  exact hT.mul contDiff_const

/-- The derivative of `y ↦ h₀(s x(y) g) exp(z β(y))`, `β(y) = logSph c (s x(y) g)`, by the
product rule. -/
theorem chartDeriv_mul_cexp {χ : ℕ → ℂˣ → ℂ} {h₀ : Langlands.GeneralLinear r ℂ → ℂ}
    (hh₀ : h₀ ∈ principalSeries ℂ r χ) (hj : (j : ℕ) = i + 1) (c : Fin r → ℝ) (z : ℂ)
    (g : Langlands.GeneralLinear r ℂ) (y : ℂ) :
    chartDeriv hj (fun x => h₀ x * cexp (z * logSph c x)) g y =
      (chartDeriv hj h₀ g y + z * (h₀ (chart i j hj y * g) *
        (lineDeriv ℝ (fun w => logSph c (chart i j hj w * g)) y 1 : ℝ))) *
        cexp (z * logSph c (chart i j hj y * g)) := by
  have hT := contDiff_chart_mul hj g
  have hh : ContDiff ℝ ∞ fun w => h₀ (chart i j hj w * g) :=
    ComplexSwapJacquet.contDiff_apply_of_val hh₀.1 hT
  have hβ : ContDiff ℝ ∞ fun w => logSph c (chart i j hj w * g) := contDiff_logSph_comp c hT
  have hD : HasLineDerivAt ℝ (fun w => h₀ (chart i j hj w * g)) (chartDeriv hj h₀ g y) y 1 :=
    ((hh.differentiable (by simp)) y).lineDifferentiableAt.hasLineDerivAt
  have hB : HasLineDerivAt ℝ (fun w => logSph c (chart i j hj w * g))
      (lineDeriv ℝ (fun w => logSph c (chart i j hj w * g)) y 1) y 1 :=
    ((hβ.differentiable (by simp)) y).lineDifferentiableAt.hasLineDerivAt
  unfold HasLineDerivAt at hD hB
  have hE := (hB.ofReal_comp.const_mul z).cexp
  have hL : HasLineDerivAt ℝ (fun w => h₀ (chart i j hj w * g) *
      cexp (z * logSph c (chart i j hj w * g))) _ y 1 := hD.mul hE
  refine hL.lineDeriv.trans ?_
  simp only [zero_smul, add_zero]
  ring

/-! ## Holomorphy of the continuation along the line -/

theorem continuous_logSph (c : Fin r → ℝ) : Continuous (logSph c) :=
  ((contMDiff_sphPow _).continuous.norm).log fun x => norm_ne_zero_iff.mpr (sphPow_ne_zero _ x)

theorem continuous_chart (hj : (j : ℕ) = i + 1) : Continuous (chart i j hj) := by
  apply UpperBruhatCoordinates.continuous_generalLinear_of_val
  simp only [chart_val]
  exact continuous_const.mul (contDiff_transvection i j).continuous

/-- The exponent `logSph c (s x(y) g_X)` at the point `(X, y)` of the stage coordinates. -/
def lineExponent (hj : (j : ℕ) = i + 1) (c : Fin r → ℝ)
    (q : (InversionRoot (cofactor i j) → ℂ) × ℂ) : ℝ :=
  logSph c (chart i j hj q.2 * stagePoint i j q.1)

theorem continuous_lineExponent (hj : (j : ℕ) = i + 1) (c : Fin r → ℝ) :
    Continuous (lineExponent hj c) :=
  (continuous_logSph c).comp (((continuous_chart hj).comp continuous_snd).mul
    ((continuous_stagePoint i j).comp continuous_fst))

/-- **Holomorphy along a line.** Let `h₀` be smooth in a principal series and `c` a real
direction. On an open set `S` stable under `z ↦ z + i` on which the derivatives of the twists
`h₀ · exp(z logSph c)` are integrable on the stage coordinates, the continuation of these twists is
holomorphic in `z`. -/
theorem differentiableOn_continuation_mul_cexp {χ : ℕ → ℂˣ → ℂ}
    {h₀ : Langlands.GeneralLinear r ℂ → ℂ} (hh₀ : h₀ ∈ principalSeries ℂ r χ)
    (hj : (j : ℕ) = i + 1) (c : Fin r → ℝ) {S : Set ℂ} (hS : IsOpen S)
    (hSI : ∀ z ∈ S, z + I ∈ S)
    (hint : ∀ z ∈ S, Integrable (fun q : (InversionRoot (cofactor i j) → ℂ) × ℂ =>
        chartDeriv hj (fun x => h₀ x * cexp (z * logSph c x)) (stagePoint i j q.1) q.2)
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure)) :
    DifferentiableOn ℂ (fun z => continuation hj (fun x => h₀ x * cexp (z * logSph c x))) S := by
  let A₁ : (InversionRoot (cofactor i j) → ℂ) × ℂ → ℂ := fun q =>
    weight i j q * chartDeriv hj h₀ (stagePoint i j q.1) q.2
  let A₂ : (InversionRoot (cofactor i j) → ℂ) × ℂ → ℂ := fun q =>
    weight i j q * (h₀ (chart i j hj q.2 * stagePoint i j q.1) *
      (lineDeriv ℝ (fun w => logSph c (chart i j hj w * stagePoint i j q.1)) q.2 1 : ℝ))
  have hkey : ∀ (z : ℂ) (q : (InversionRoot (cofactor i j) → ℂ) × ℂ), weight i j q *
      chartDeriv hj (fun x => h₀ x * cexp (z * logSph c x)) (stagePoint i j q.1) q.2 =
        A₁ q * cexp (z * lineExponent hj c q) + z * (A₂ q * cexp (z * lineExponent hj c q)) := by
    intro z q
    rw [chartDeriv_mul_cexp hh₀ hj]
    simp only [A₁, A₂, lineExponent]
    ring
  have hW : ∀ z ∈ S, Integrable (fun q => weight i j q *
      chartDeriv hj (fun x => h₀ x * cexp (z * logSph c x)) (stagePoint i j q.1) q.2)
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure) :=
    fun z hz => (hint z hz).bdd_mul (c := 1) continuous_weight.aestronglyMeasurable
      (Eventually.of_forall fun q => (norm_weight q).le)
  have hexp : ∀ q, ‖cexp (-I * (lineExponent hj c q : ℂ))‖ ≤ 1 := fun q => by
    rw [Complex.norm_exp]
    simp
  have h2 : ∀ z ∈ S, Integrable (fun q => A₂ q * cexp (z * lineExponent hj c q))
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure) := by
    intro z hz
    have hcexp : Continuous fun q => cexp (-I * (lineExponent hj c q : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_lineExponent hj c)))
    have hm : Integrable (fun q => cexp (-I * (lineExponent hj c q : ℂ)) *
        (weight i j q * chartDeriv hj (fun x => h₀ x * cexp ((z + I) * logSph c x))
          (stagePoint i j q.1) q.2))
        ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
          complexStandardMeasure.measure) :=
      (hW (z + I) (hSI z hz)).bdd_mul (c := 1) hcexp.aestronglyMeasurable
        (Eventually.of_forall hexp)
    refine ((hm.sub (hW z hz)).const_mul (-I)).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply, hkey]
    have e1 : cexp ((z + I) * lineExponent hj c q) =
        cexp (z * lineExponent hj c q) * cexp (I * lineExponent hj c q) := by
      rw [← Complex.exp_add]
      ring_nf
    have e2 : cexp (I * lineExponent hj c q) * cexp (-I * lineExponent hj c q) = 1 := by
      rw [← Complex.exp_add]
      simp
    linear_combination (-I * (A₁ q + (z + I) * A₂ q) * cexp (-I * lineExponent hj c q)) * e1 +
      (-I * (A₁ q + (z + I) * A₂ q) * cexp (z * lineExponent hj c q)) * e2 +
      (-(A₂ q * cexp (z * lineExponent hj c q))) * Complex.I_sq
  have h1 : ∀ z ∈ S, Integrable (fun q => A₁ q * cexp (z * lineExponent hj c q))
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure) := by
    intro z hz
    refine ((hW z hz).sub ((h2 z hz).const_mul z)).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply, hkey]
    ring
  have hBm := (continuous_lineExponent hj c).measurable
  have hd1 := Langlands.Global.RankinSelbergGlobal.differentiableOn_integral_mul_cexp
    (A := A₁) hBm hS h1
  have hd2 := Langlands.Global.RankinSelbergGlobal.differentiableOn_integral_mul_cexp
    (A := A₂) hBm hS h2
  refine ((hd1.add (differentiableOn_id.mul hd2)).const_mul (4 * (Real.pi : ℂ) * I)⁻¹).congr
    fun z hz => ?_
  rw [continuation_eq_integral_prod hj (hint z hz)]
  congr 1
  simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  rw [← integral_const_mul, ← integral_add (h1 z hz) ((h2 z hz).const_mul z)]
  exact integral_congr_ae (Eventually.of_forall fun q => hkey z q)

/-! ## Strips and the direction `eᵢ - eⱼ` -/

/-- The vertical strip `a < Re z < b`. -/
def strip (a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b}

theorem strip_eq (a b : ℝ) : strip a b = {z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b} :=
  Set.ext fun _ => Iff.rfl

theorem isOpen_strip (a b : ℝ) : IsOpen (strip a b) := by
  rw [strip_eq]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem isPreconnected_strip (a b : ℝ) : IsPreconnected (strip a b) := by
  rw [strip_eq]
  exact ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected

theorem add_I_mem_strip {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) : z + I ∈ strip a b := by
  simpa [strip] using hz

/-- The real direction `eᵢ - eⱼ`. -/
def rootDirection (i j : Fin r) : Fin r → ℝ :=
  fun l => if l = i then 1 else if l = j then -1 else 0

theorem rootDirection_bound (a b : Fin r) :
    -2 ≤ rootDirection i j a - rootDirection i j b ∧
      rootDirection i j a - rootDirection i j b ≤ 2 := by
  simp only [rootDirection]
  split_ifs <;> norm_num

theorem rootDirection_sub (hj : (j : ℕ) = i + 1) :
    rootDirection i j i - rootDirection i j j = 2 := by
  have hji : j ≠ i := (ne_of_val_eq_succ hj).symm
  norm_num [rootDirection, hji]

theorem shiftParam_sub (t : Fin r → ℂ) (a b : Fin r) :
    (shiftParam i j t a - shiftParam i j t b).re =
      (t a - t b).re + (rootDirection i j a - rootDirection i j b) / 2 := by
  simp only [shiftParam, rootDirection, Complex.sub_re, Complex.ofReal_re]
  split_ifs <;> ring

/-! ## The entire continuation along the line -/

/-- The Jacquet integrand is integrable at dominant parameters. -/
theorem integrable_jacquetIntegrand {k : Fin r → ℤ} {t : Fin r → ℂ}
    {h : Langlands.GeneralLinear r ℂ → ℂ}
    (hh : h ∈ principalSeries ℂ r (kpComplexCharacterFamily k t))
    (ht : t ∈ kpComplexDominantRegion r) (l : Fin r) :
    Integrable (kpComplexCoordinateJacquetIntegrand h)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := l.2; omega⟩
  exact integrable_kpComplexCoordinateJacquetIntegrand
    (kpComplexCharacterFamily_isPhasePower k t) (isStrictlyDominant_kpExponent ht)
    hh.1.continuous hh.2

/-- **The entire continuation is the explicit continuation.** Let `Λ` be an entire continuation
of the Jacquet integral for `k`, and `h₀` in the principal series of `(k, u₀)`, where
`0 < Re(u₀ⱼ - u₀ᵢ) < 1/2` and `Re(u₀_a - u₀_b) > 2` for the other pairs `a < b`. Then
`Λ u₀ h₀ = continuation hj h₀`. Both sides are holomorphic along the line `u₀ + z (eᵢ - eⱼ)` of
the flat family `lineFamily h₀ u₀` on a strip containing `0`, and they agree where the line is
dominant. -/
theorem entireContinuation_eq_continuation {k : Fin r → ℤ}
    {Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (hΛ : IsKPComplexEntireJacquetContinuation k Λ) (hj : (j : ℕ) = i + 1)
    {u₀ : Fin r → ℂ} {h₀ : Langlands.GeneralLinear r ℂ → ℂ}
    (hh₀ : h₀ ∈ principalSeries ℂ r (kpComplexCharacterFamily k u₀))
    (hσ0 : 0 < (u₀ j - u₀ i).re) (hσ1 : (u₀ j - u₀ i).re < 1 / 2)
    (hother : ∀ a b : Fin r, a < b → ¬(a = i ∧ b = j) → 2 < (u₀ a - u₀ b).re) :
    Λ u₀ h₀ = continuation hj h₀ := by
  have hij : i < j := lt_of_val_eq_succ hj
  let u : ℂ → Fin r → ℂ := fun z => u₀ + fun l => z * (rootDirection i j l : ℂ)
  obtain ⟨hdiff, hdom⟩ := hΛ (lineFamily h₀ u₀) (isKPComplexFlatFamily_lineFamily hh₀)
  have hline : ∀ z, lineFamily h₀ u₀ (u z) =
      fun x => h₀ x * cexp (z * logSph (rootDirection i j) x) :=
    fun z => funext (lineFamily_line h₀ u₀ (rootDirection i j) z)
  have hmem : ∀ z, lineFamily h₀ u₀ (u z) ∈
      principalSeries ℂ r (kpComplexCharacterFamily k (u z)) := fun z => lineFamily_mem hh₀ (u z)
  have hu : ∀ (z : ℂ) (a b : Fin r), (u z a - u z b).re =
      (u₀ a - u₀ b).re + z.re * (rootDirection i j a - rootDirection i j b) := by
    intro z a b
    simp only [u, Pi.add_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hσ' : (u₀ i - u₀ j).re = -(u₀ j - u₀ i).re := by
    simp only [Complex.sub_re]
    ring
  -- On the strip `(Re σ₀/2 - 1/4, 1/2)` the derivatives are integrable.
  have hS : ∀ z ∈ strip ((u₀ j - u₀ i).re / 2 - 1 / 4) (1 / 2),
      -(1 / 2) < (u z i - u z j).re ∧ shiftParam i j (u z) ∈ kpComplexDominantRegion r := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨by rw [hu, rootDirection_sub hj, hσ']; linarith, fun a b hab => ?_⟩
    rw [shiftParam_sub, hu]
    by_cases h : a = i ∧ b = j
    · rw [h.1, h.2, rootDirection_sub hj, hσ']
      linarith
    · have hX := hother a b hab h
      have hb := rootDirection_bound (i := i) (j := j) a b
      have key : (z.re + 1 / 2) * (-2) ≤
          (z.re + 1 / 2) * (rootDirection i j a - rootDirection i j b) :=
        mul_le_mul_of_nonneg_left hb.1 (by linarith)
      have e : z.re * (rootDirection i j a - rootDirection i j b) +
          (rootDirection i j a - rootDirection i j b) / 2 =
          (z.re + 1 / 2) * (rootDirection i j a - rootDirection i j b) := by ring
      linarith
  have hint : ∀ z ∈ strip ((u₀ j - u₀ i).re / 2 - 1 / 4) (1 / 2),
      Integrable (fun q : (InversionRoot (cofactor i j) → ℂ) × ℂ =>
        chartDeriv hj (fun x => h₀ x * cexp (z * logSph (rootDirection i j) x))
          (stagePoint i j q.1) q.2)
      ((kpComplexCoordinateMeasure (InversionRoot (cofactor i j))).prod
        complexStandardMeasure.measure) := by
    intro z hz
    rw [← hline z]
    exact integrable_chartDeriv (hmem z) hj (hS z hz).1 (hS z hz).2
  have hψ := differentiableOn_continuation_mul_cexp hh₀ hj (rootDirection i j)
    (isOpen_strip _ _) (fun z hz => add_I_mem_strip hz) hint
  have hφ : Differentiable ℂ fun z => Λ (u z) (lineFamily h₀ u₀ (u z)) := by
    have hu' : Differentiable ℂ u :=
      (differentiable_const u₀).add (differentiable_pi.mpr fun l => differentiable_id.mul_const _)
    exact hdiff.comp hu'
  -- On the strip `(Re σ₀/2, 1/2)` the line is dominant.
  have hD : ∀ z ∈ strip ((u₀ j - u₀ i).re / 2) (1 / 2), u z ∈ kpComplexDominantRegion r := by
    intro z hz a b hab
    obtain ⟨hz1, hz2⟩ := hz
    rw [hu]
    by_cases h : a = i ∧ b = j
    · rw [h.1, h.2, rootDirection_sub hj, hσ']
      linarith
    · have hX := hother a b hab h
      have hb := rootDirection_bound (i := i) (j := j) a b
      have key : z.re * (-2) ≤ z.re * (rootDirection i j a - rootDirection i j b) :=
        mul_le_mul_of_nonneg_left hb.1 (by linarith)
      linarith
  have hEq : ∀ z ∈ strip ((u₀ j - u₀ i).re / 2) (1 / 2), Λ (u z) (lineFamily h₀ u₀ (u z)) =
      continuation hj (fun x => h₀ x * cexp (z * logSph (rootDirection i j) x)) := by
    intro z hz
    rw [hdom (u z) (hD z hz), ← hline z, continuation_eq (hmem z) hj (hD z hz i j hij)
      (integrable_jacquetIntegrand (hmem z) (hD z hz) i)]
  have hz₁ : ((3 / 8 : ℝ) : ℂ) ∈ strip ((u₀ j - u₀ i).re / 2) (1 / 2) := by
    simp only [strip, Set.mem_ofPred_eq, Complex.ofReal_re]
    constructor <;> linarith
  have hsub : ∀ z ∈ strip ((u₀ j - u₀ i).re / 2) (1 / 2),
      z ∈ strip ((u₀ j - u₀ i).re / 2 - 1 / 4) (1 / 2) :=
    fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have heqOn := (hφ.differentiableOn.analyticOnNhd (isOpen_strip _ _)).eqOn_of_preconnected_of_eventuallyEq
    (hψ.analyticOnNhd (isOpen_strip _ _)) (isPreconnected_strip _ _) (hsub _ hz₁)
    (Filter.eventually_of_mem ((isOpen_strip _ _).mem_nhds hz₁) hEq)
  have h0 : (0 : ℂ) ∈ strip ((u₀ j - u₀ i).re / 2 - 1 / 4) (1 / 2) := by
    simp only [strip, Set.mem_ofPred_eq, Complex.zero_re]
    constructor <;> linarith
  have hat0 := heqOn h0
  have hu0 : u 0 = u₀ := by
    funext l
    simp [u]
  simp only [hu0, lineFamily_self, zero_mul, Complex.exp_zero, mul_one] at hat0
  exact hat0

/-! ## The region `W` -/

/-- The pairs `a < b` other than `(i, j)`. -/
def otherPairs (i j : Fin r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬(p.1 = i ∧ p.2 = j)

theorem mem_otherPairs {a b : Fin r} : (a, b) ∈ otherPairs i j ↔ a < b ∧ ¬(a = i ∧ b = j) := by
  simp only [otherPairs, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The open set of parameters `s` with `0 < Re(sᵢ - sⱼ) < 1/2` and `Re(s_a - s_b) > 2` for the
other pairs `a < b`. -/
def region (i j : Fin r) : Set (Fin r → ℂ) :=
  {s | 0 < (s i - s j).re ∧ (s i - s j).re < 1 / 2 ∧
    ∀ p ∈ otherPairs i j, 2 < (s p.1 - s p.2).re}

theorem isOpen_region : IsOpen (region i j) := by
  have hc : ∀ a b : Fin r, Continuous fun s : Fin r → ℂ => (s a - s b).re := fun a b =>
    Complex.continuous_re.comp ((continuous_apply a).sub (continuous_apply b))
  have h : region i j = {s : Fin r → ℂ | 0 < (s i - s j).re} ∩
      ({s : Fin r → ℂ | (s i - s j).re < 1 / 2} ∩
        ⋂ p ∈ otherPairs i j, {s : Fin r → ℂ | 2 < (s p.1 - s p.2).re}) := by
    ext s
    simp only [region, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  exact (isOpen_lt continuous_const (hc i j)).inter ((isOpen_lt (hc i j) continuous_const).inter
    (isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (hc p.1 p.2)))

theorem region_subset (hj : (j : ℕ) = i + 1) :
    region i j ⊆ kpComplexIntertwiningRegion (Equiv.swap i j) := by
  intro s hs a b hab hba
  obtain ⟨rfl, rfl⟩ := (isInversionRoot_swap_iff hj a b).mp
    (by simpa [IsInversionRoot, Equiv.swap_inv] using And.intro hab hba)
  exact hs.1

theorem dominant_of_mem_region {s : Fin r → ℂ} (hs : s ∈ region i j) :
    s ∈ kpComplexDominantRegion r := by
  intro a b hab
  by_cases h : a = i ∧ b = j
  · rw [h.1, h.2]
    exact hs.1
  · have := hs.2.2 (a, b) (mem_otherPairs.mpr ⟨hab, h⟩)
    dsimp only at this
    linarith

/-- A point of the region: `s_l = -3l + 11/4 · [i < l]`. -/
def regionPoint (i : Fin r) : Fin r → ℂ :=
  fun l => ((-3 * ((l : ℕ) : ℝ) + if i < l then 11 / 4 else 0 : ℝ) : ℂ)

theorem regionPoint_mem (hj : (j : ℕ) = i + 1) : regionPoint i ∈ region i j := by
  have hij : i < j := lt_of_val_eq_succ hj
  have hre : ∀ a b : Fin r, (regionPoint i a - regionPoint i b).re =
      (-3 * ((a : ℕ) : ℝ) + if i < a then 11 / 4 else 0) -
        (-3 * ((b : ℕ) : ℝ) + if i < b then 11 / 4 else 0) := by
    intro a b
    simp only [regionPoint, Complex.sub_re, Complex.ofReal_re]
  have hji : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast hj
  have hii : ¬ i < i := lt_irrefl i
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · rw [hre, ite_eq_right hii, ite_eq_left hij, hji]
    linarith
  · rw [hre, ite_eq_right hii, ite_eq_left hij, hji]
    linarith
  · obtain ⟨a, b⟩ := p
    obtain ⟨hab, hne⟩ := mem_otherPairs.mp hp
    dsimp only
    rw [hre]
    have hab' : (a : ℕ) < b := hab
    have hab1 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab'
    by_cases ha : i < a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
      linarith
    · rw [ite_eq_right ha]
      by_cases hb : i < b
      · rw [ite_eq_left hb]
        have hai : (a : ℕ) ≤ i := not_lt.mp fun h => ha h
        have hib : (i : ℕ) < b := hb
        have h2 : (a : ℕ) + 2 ≤ b := by
          by_contra hc
          exact hne ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        have h2' : ((a : ℕ) : ℝ) + 2 ≤ (b : ℕ) := by exact_mod_cast h2
        linarith
      · rw [ite_eq_right hb]
        linarith

/-- For a pair `a < b` other than `(i, j)`, the transposition `τ = (i j)` keeps the order and
does not produce `(i, j)`. -/
theorem swap_lt_swap (hj : (j : ℕ) = i + 1) {a b : Fin r} (hab : a < b)
    (hne : ¬(a = i ∧ b = j)) :
    (Equiv.swap i j a, Equiv.swap i j b) ∈ otherPairs i j := by
  have hI : ¬(Equiv.swap i j b < Equiv.swap i j a) := fun h =>
    hne ((isInversionRoot_swap_iff hj a b).mp
      (by simpa [IsInversionRoot, Equiv.swap_inv] using And.intro hab h))
  have hle : Equiv.swap i j a ≤ Equiv.swap i j b := not_lt.mp hI
  have hne' : Equiv.swap i j a ≠ Equiv.swap i j b := fun e =>
    hab.ne ((Equiv.swap i j).injective e)
  refine mem_otherPairs.mpr ⟨lt_of_le_of_ne hle hne', fun ⟨e1, e2⟩ => ?_⟩
  have ha : a = j := by
    rw [← Equiv.swap_apply_self i j a, e1, Equiv.swap_apply_left]
  have hb : b = i := by
    rw [← Equiv.swap_apply_self i j b, e2, Equiv.swap_apply_right]
  rw [ha, hb] at hab
  exact lt_asymm hab (lt_of_val_eq_succ hj)

/-! ## The functional equation on the region -/

/-- **The functional equation at a point of the region.** -/
theorem functionalEquation_of_mem_region {k : Fin r → ℤ} (hj : (j : ℕ) = i + 1)
    {Λ Λ' : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (hΛ : IsKPComplexEntireJacquetContinuation k Λ)
    (hΛ' : IsKPComplexEntireJacquetContinuation (k ∘ Equiv.swap i j) Λ')
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F)
    (hF0 : F 0 ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k 0))
      (unitaryCompact ℂ r))
    {s₀ : Fin r → ℂ} (hs₀ : s₀ ∈ region i j) :
    Λ' (s₀ ∘ Equiv.swap i j) (kpComplexIntertwiningIntegral (Equiv.swap i j) (F s₀)) =
      kpComplexJacquetFactor (Equiv.swap i j) k s₀ * Λ s₀ (F s₀) := by
  have hdom₀ := dominant_of_mem_region hs₀
  obtain ⟨hσ0, hσ1, hrest⟩ := hs₀
  have hK := intertwiningIntegral_mem (mem_kFinite hF hF0 s₀) hj hσ0
  have he : (s₀ ∘ Equiv.swap i j) j - (s₀ ∘ Equiv.swap i j) i = s₀ i - s₀ j := by
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [entireContinuation_eq_continuation hΛ' hj (Submodule.mem_inf.mp hK).1
      (by rw [he]; exact hσ0) (by rw [he]; exact hσ1)
      (fun a b hab hne => hrest _ (swap_lt_swap hj hab hne)),
    continuation_intertwiningIntegral (hF.1 s₀) hj hσ0 hσ1
      (integrable_jacquetIntegrand (hF.1 s₀) hdom₀ i),
    kpComplexJacquetFactor_swap k s₀ hj, (hΛ F hF).2 s₀ hdom₀]

end Langlands.KazhdanPatterson.SimpleFunctionalEquation

namespace Langlands.KazhdanPatterson

open SimpleFunctionalEquation in
/-- **Kazhdan–Patterson, Theorem I.6.6, for a simple reflection** `σ = (i i+1)` and entire
continuations of the Jacquet integral of `GL_r(ℂ)`. -/
theorem kpComplexSimpleJacquetFunctionalEquation :
    KPComplexSimpleJacquetFunctionalEquationStatement := by
  intro r k i j hj Λ Λ' hΛ hΛ' F hF hF0
  rw [Equiv.symm_swap] at hΛ'
  refine ⟨region i j, isOpen_region, ⟨regionPoint i, regionPoint_mem hj⟩, region_subset hj,
    fun s hs => ?_⟩
  rw [Equiv.symm_swap]
  exact functionalEquation_of_mem_region hj hΛ hΛ' hF hF0 hs

end Langlands.KazhdanPatterson
