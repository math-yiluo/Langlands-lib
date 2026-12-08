import Langlands.Covering.KazhdanPatterson.KPComplexJacquetIntegrability

/-!
# Integration by parts in the Kazhdan–Patterson Jacquet integral

The phase `ē(∑ᵢ n_{i,i+1})` of the Jacquet integrand as an explicit exponential, the Jacquet
functional `φ ↦ ∫ ē(∑ᵢ n_{i,i+1}) φ` on functions of the coordinates, and integration by parts
along constant directions and along polynomial vector fields. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### The phase -/

/-- The sum of the coordinates at the simple roots `(i, i + 1)`. -/
def adjSum (x : Coord r → ℂ) : ℂ := ∑ p : Coord r, if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0

/-- `adjSum` as a continuous real-linear map. -/
def adjSumCLM : (Coord r → ℂ) →L[ℝ] ℂ :=
  ∑ p : Coord r, if (p.1.2 : ℕ) = p.1.1 + 1 then
    (ContinuousLinearMap.proj p : (Coord r → ℂ) →L[ℂ] ℂ).restrictScalars ℝ else 0

theorem adjSumCLM_apply (v : Coord r → ℂ) : adjSumCLM v = adjSum v := by
  simp only [adjSumCLM, adjSum, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- The constant `-4πi Re` of the logarithmic derivative of the phase. -/
def phaseRate (v : Coord r → ℂ) : ℂ := -(((4 * Real.pi * (adjSum v).re : ℝ) : ℂ) * Complex.I)

/-- The phase `ē(∑ᵢ n_{i,i+1})` of the Jacquet integrand. -/
def phase (x : Coord r → ℂ) : ℂ := Complex.exp (phaseRate x)

theorem conj_complexStandardCharacter_adjSum (x : Coord r → ℂ) :
    conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter (adjSum x) : Circle) : ℂ) =
      phase x := by
  have h : ((Langlands.LocalFactor.Archimedean.complexStandardCharacter (adjSum x) : Circle) : ℂ) =
      Complex.exp (((2 * Real.pi * (2 * (adjSum x).re) : ℝ) : ℂ) * Complex.I) := by
    change ((Real.fourierChar (Algebra.trace ℝ ℂ (adjSum x)) : Circle) : ℂ) = _
    rw [Algebra.trace_complex_apply, Real.fourierChar_apply]
  rw [h, ← Complex.exp_conj, phase, phaseRate]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem norm_phase (x : Coord r → ℂ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp, phaseRate]
  simp

theorem phaseRate_linear : ∀ v w : Coord r → ℂ, ∀ a b : ℝ,
    phaseRate (a • v + b • w) = a * phaseRate v + b * phaseRate w := by
  intro v w a b
  have h : adjSum (a • v + b • w) = a * adjSum v + b * adjSum w := by
    rw [← adjSumCLM_apply, map_add, map_smul, map_smul, adjSumCLM_apply, adjSumCLM_apply]
    simp [Complex.real_smul]
  simp only [phaseRate, h]
  push_cast
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  push_cast; ring

/-- `phaseRate` as a continuous real-linear map. -/
def phaseRateCLM : (Coord r → ℂ) →L[ℝ] ℂ :=
  (-(4 * (Real.pi : ℂ)) * Complex.I) • (Complex.ofRealCLM.comp (Complex.reCLM.comp adjSumCLM))

theorem phaseRateCLM_apply (v : Coord r → ℂ) : phaseRateCLM v = phaseRate v := by
  simp only [phaseRateCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    adjSumCLM_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply, phaseRate, smul_eq_mul]
  push_cast; ring

theorem hasFDerivAt_phase (x : Coord r → ℂ) :
    HasFDerivAt phase (phase x • phaseRateCLM) x := by
  have h1 : HasFDerivAt (fun y : Coord r → ℂ => phaseRateCLM y) phaseRateCLM x :=
    phaseRateCLM.hasFDerivAt
  have h2 := h1.cexp
  have hfun : (fun y : Coord r → ℂ => Complex.exp (phaseRateCLM y)) = phase := by
    funext y; rw [phaseRateCLM_apply, phase]
  rw [hfun, phaseRateCLM_apply] at h2
  exact h2

theorem differentiable_phase : Differentiable ℝ (phase (r := r)) :=
  fun x => (hasFDerivAt_phase x).differentiableAt

theorem fderiv_phase_apply (x v : Coord r → ℂ) :
    fderiv ℝ phase x v = phase x * phaseRate v := by
  rw [(hasFDerivAt_phase x).fderiv, ContinuousLinearMap.smul_apply, phaseRateCLM_apply,
    smul_eq_mul]

/-! ### The Jacquet functional on functions of the coordinates -/

instance coordMeasure_isAddHaarMeasure : (coordMeasure r).IsAddHaarMeasure := by
  unfold coordMeasure kpComplexCoordinateMeasure
  infer_instance

/-- `φ ↦ ∫ ē(∑ᵢ n_{i,i+1}) φ`. -/
def jac (φ : (Coord r → ℂ) → ℂ) : ℂ := ∫ x, phase x * φ x ∂coordMeasure r

theorem kpComplexCoordinateJacquetIntegral_eq_jac (f : G → ℂ) :
    kpComplexCoordinateJacquetIntegral f = jac (nPic f) := by
  unfold kpComplexCoordinateJacquetIntegral jac
  congr 1
  funext x
  rw [kpComplexCoordinateJacquetIntegrand_eq_nPic]
  exact congrArg (fun z => z * nPic f x) (conj_complexStandardCharacter_adjSum x)

theorem integrable_phase_mul_iff (φ : (Coord r → ℂ) → ℂ) (hφ : AEStronglyMeasurable φ (coordMeasure r)) :
    Integrable (fun x => phase x * φ x) (coordMeasure r) ↔ Integrable φ (coordMeasure r) := by
  constructor
  · intro h
    refine h.norm.mono' hφ (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_phase, one_mul]
  · intro h
    refine h.norm.mono' ((differentiable_phase.continuous.aestronglyMeasurable).mul hφ)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_phase, one_mul]

theorem jac_add {φ ψ : (Coord r → ℂ) → ℂ} (hφ : Integrable φ (coordMeasure r))
    (hψ : Integrable ψ (coordMeasure r)) (hφm : AEStronglyMeasurable φ (coordMeasure r))
    (hψm : AEStronglyMeasurable ψ (coordMeasure r)) :
    jac (φ + ψ) = jac φ + jac ψ := by
  unfold jac
  simp only [Pi.add_apply, mul_add]
  exact integral_add ((integrable_phase_mul_iff φ hφm).2 hφ) ((integrable_phase_mul_iff ψ hψm).2 hψ)

/-! ### Integration by parts along a constant direction -/

/-- **Integration by parts along a constant direction.** -/
theorem jac_mul_fderiv {f Φ : (Coord r → ℂ) → ℂ} (hf : Differentiable ℝ f)
    (hΦ : Differentiable ℝ Φ) (v : Coord r → ℂ)
    (h1 : Integrable (fun x => f x * Φ x) (coordMeasure r))
    (h2 : Integrable (fun x => f x * fderiv ℝ Φ x v) (coordMeasure r))
    (h3 : Integrable (fun x => (fderiv ℝ f x v + phaseRate v * f x) * Φ x) (coordMeasure r)) :
    jac (fun x => f x * fderiv ℝ Φ x v) =
      -jac (fun x => (fderiv ℝ f x v + phaseRate v * f x) * Φ x) := by
  have hpf : Differentiable ℝ (fun x => phase x * f x) := differentiable_phase.mul hf
  have hderiv : ∀ x, fderiv ℝ (fun x => phase x * f x) x v =
      phase x * (fderiv ℝ f x v + phaseRate v * f x) := by
    intro x
    rw [fderiv_fun_mul (differentiable_phase x) (hf x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      fderiv_phase_apply]
    ring
  have hmeasΦ : AEStronglyMeasurable Φ (coordMeasure r) := hΦ.continuous.aestronglyMeasurable
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := coordMeasure r)
    (f := fun x => phase x * f x) (g := Φ) (v := v) ?_ ?_ ?_ (fun x _ => hpf x) (fun x _ => hΦ x)
  · unfold jac
    calc ∫ x, phase x * (f x * fderiv ℝ Φ x v) ∂coordMeasure r
        = ∫ x, (phase x * f x) * fderiv ℝ Φ x v ∂coordMeasure r := by
          congr 1; funext x; ring
      _ = -∫ x, fderiv ℝ (fun x => phase x * f x) x v * Φ x ∂coordMeasure r := hIBP
      _ = -∫ x, phase x * ((fderiv ℝ f x v + phaseRate v * f x) * Φ x) ∂coordMeasure r := by
          congr 1; congr 1; funext x; rw [hderiv]; ring
  · have := (integrable_phase_mul_iff _ (h3.aestronglyMeasurable)).2 h3
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hderiv]; ring
  · have := (integrable_phase_mul_iff _ (h2.aestronglyMeasurable)).2 h2
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  · have := (integrable_phase_mul_iff _ (h1.aestronglyMeasurable)).2 h1
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring

/-! ### Integration by parts along a polynomial vector field -/

/-- The basis vector at a coordinate. -/
def basisVec (p : Coord r) : Coord r → ℂ := Pi.single p 1

theorem eq_sum_basisVec (v : Coord r → ℂ) :
    v = ∑ p, ((v p).re • basisVec p + (v p).im • (Complex.I • basisVec p)) := by
  funext q
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, basisVec, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.real_smul]
  rw [Finset.sum_eq_single q]
  · simp only [ite_true]
    conv_lhs => rw [← Complex.re_add_im (v q)]
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

theorem clm_apply_eq_sum (L : (Coord r → ℂ) →L[ℝ] ℂ) (v : Coord r → ℂ) :
    L v = ∑ p, (((v p).re : ℂ) * L (basisVec p) +
      ((v p).im : ℂ) * L (Complex.I • basisVec p)) := by
  conv_lhs => rw [eq_sum_basisVec v]
  simp only [map_sum, map_add, map_smul, Complex.real_smul]

/-- The real divergence of a vector field. -/
def divR (y : (Coord r → ℂ) → (Coord r → ℂ)) (x : Coord r → ℂ) : ℂ :=
  ∑ p, (fderiv ℝ (fun z => ((y z p).re : ℂ)) x (basisVec p) +
    fderiv ℝ (fun z => ((y z p).im : ℂ)) x (Complex.I • basisVec p))

theorem re_mem_wS {W : ℤ} {g : PolyFun r} (hg : g ∈ wS r W) :
    (fun x => ((g x).re : ℂ)) ∈ wS r W := by
  have h := (wS r W).smul_mem (1 / 2 : ℂ) ((wS r W).add_mem hg (conj_mem_weightSpace _ hg))
  convert h using 1
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Complex.re_eq_add_conj]
  ring

theorem im_mem_wS {W : ℤ} {g : PolyFun r} (hg : g ∈ wS r W) :
    (fun x => ((g x).im : ℂ)) ∈ wS r W := by
  have h := (wS r W).smul_mem (-(Complex.I / 2)) ((wS r W).sub_mem hg (conj_mem_weightSpace _ hg))
  convert h using 1
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Complex.im_eq_sub_conj]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem fieldDeriv_const_mem_wS {W : ℤ} {g : PolyFun r} (hg : g ∈ wS r W) (v : Coord r → ℂ) :
    (fun x => fderiv ℝ g x v) ∈ wS r W := by
  have h := fieldDeriv_mem_weightSpace (coordHt (r := r)) (fun _ => v) 0
    (fun e => const_mem_weightSpace _ _ (by simp)) hg
  rw [add_zero] at h
  exact h

/-- **Integration by parts along a polynomial vector field.** -/
theorem jac_mul_fderiv_field {W₁ W₂ : ℤ} {f Φ : PolyFun r} {y : (Coord r → ℂ) → (Coord r → ℂ)}
    (hf : f ∈ wS r W₁) (hy : ∀ p, (fun x => y x p) ∈ wS r W₂) (hΦ : Differentiable ℝ Φ)
    (hint₁ : ∀ g ∈ wS r (W₁ + W₂), Integrable (fun x => g x * Φ x) (coordMeasure r))
    (hint₂ : ∀ g ∈ wS r (W₁ + W₂), ∀ v, Integrable (fun x => g x * fderiv ℝ Φ x v) (coordMeasure r)) :
    jac (fun x => f x * fderiv ℝ Φ x (y x)) =
      -jac (fun x => (fderiv ℝ f x (y x) + f x * divR y x + phaseRate (y x) * f x) * Φ x) := by
  -- the coefficient functions
  set a : Coord r → PolyFun r := fun p x => ((y x p).re : ℂ) * f x with ha
  set b : Coord r → PolyFun r := fun p x => ((y x p).im : ℂ) * f x with hb
  have ha_mem : ∀ p, a p ∈ wS r (W₁ + W₂) := fun p => by
    have := mul_mem_weightSpace _ (re_mem_wS (hy p)) hf
    rwa [add_comm] at this
  have hb_mem : ∀ p, b p ∈ wS r (W₁ + W₂) := fun p => by
    have := mul_mem_weightSpace _ (im_mem_wS (hy p)) hf
    rwa [add_comm] at this
  have hdiff : ∀ g ∈ wS r (W₁ + W₂), Differentiable ℝ g :=
    fun g hg => differentiable_of_mem_weightSpace _ hg
  have hf' : Differentiable ℝ f := differentiable_of_mem_weightSpace _ hf
  have hre : ∀ p, Differentiable ℝ fun z => ((y z p).re : ℂ) :=
    fun p => differentiable_of_mem_weightSpace _ (re_mem_wS (hy p))
  have him : ∀ p, Differentiable ℝ fun z => ((y z p).im : ℂ) :=
    fun p => differentiable_of_mem_weightSpace _ (im_mem_wS (hy p))
  -- the integration by parts for each term
  have hterm : ∀ (g : PolyFun r), g ∈ wS r (W₁ + W₂) → ∀ v : Coord r → ℂ,
      jac (fun x => g x * fderiv ℝ Φ x v) =
        -jac (fun x => (fderiv ℝ g x v + phaseRate v * g x) * Φ x) := by
    intro g hg v
    refine jac_mul_fderiv (hdiff g hg) hΦ v (hint₁ g hg) (hint₂ g hg v) ?_
    apply hint₁
    exact (wS r _).add_mem (fieldDeriv_const_mem_wS hg v) ((wS r _).smul_mem _ hg)
  -- pointwise expansions
  have hleft : (fun x => f x * fderiv ℝ Φ x (y x)) = ∑ p,
      ((fun x => a p x * fderiv ℝ Φ x (basisVec p)) +
        fun x => b p x * fderiv ℝ Φ x (Complex.I • basisVec p)) := by
    funext x
    rw [clm_apply_eq_sum (fderiv ℝ Φ x) (y x), Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.add_apply, ha, hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hright : (fun x => (fderiv ℝ f x (y x) + f x * divR y x + phaseRate (y x) * f x) * Φ x) =
      ∑ p, ((fun x => (fderiv ℝ (a p) x (basisVec p) + phaseRate (basisVec p) * a p x) * Φ x) +
        fun x => (fderiv ℝ (b p) x (Complex.I • basisVec p) +
          phaseRate (Complex.I • basisVec p) * b p x) * Φ x) := by
    funext x
    simp only [Finset.sum_apply, Pi.add_apply]
    simp only [← add_mul]
    rw [← Finset.sum_mul]
    congr 1
    have hda : ∀ p v, fderiv ℝ (a p) x v = fderiv ℝ (fun z => ((y z p).re : ℂ)) x v * f x +
        ((y x p).re : ℂ) * fderiv ℝ f x v := by
      intro p v
      rw [ha, fderiv_fun_mul ((hre p) x) (hf' x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hdb : ∀ p v, fderiv ℝ (b p) x v = fderiv ℝ (fun z => ((y z p).im : ℂ)) x v * f x +
        ((y x p).im : ℂ) * fderiv ℝ f x v := by
      intro p v
      rw [hb, fderiv_fun_mul ((him p) x) (hf' x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [hda, hdb]
    simp only [ha, hb]
    rw [clm_apply_eq_sum (fderiv ℝ f x) (y x), divR, ← phaseRateCLM_apply,
      clm_apply_eq_sum phaseRateCLM (y x)]
    simp only [phaseRateCLM_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  -- integrability of the pieces
  have hmeas : ∀ g : PolyFun r, Integrable g (coordMeasure r) → AEStronglyMeasurable g (coordMeasure r) :=
    fun g h => h.aestronglyMeasurable
  have hL : ∀ p, Integrable (fun x => a p x * fderiv ℝ Φ x (basisVec p)) (coordMeasure r) ∧
      Integrable (fun x => b p x * fderiv ℝ Φ x (Complex.I • basisVec p)) (coordMeasure r) :=
    fun p => ⟨hint₂ _ (ha_mem p) _, hint₂ _ (hb_mem p) _⟩
  have hR : ∀ p, Integrable (fun x => (fderiv ℝ (a p) x (basisVec p) +
        phaseRate (basisVec p) * a p x) * Φ x) (coordMeasure r) ∧
      Integrable (fun x => (fderiv ℝ (b p) x (Complex.I • basisVec p) +
        phaseRate (Complex.I • basisVec p) * b p x) * Φ x) (coordMeasure r) :=
    fun p => ⟨hint₁ _ ((wS r _).add_mem (fieldDeriv_const_mem_wS (ha_mem p) _)
        ((wS r _).smul_mem _ (ha_mem p))),
      hint₁ _ ((wS r _).add_mem (fieldDeriv_const_mem_wS (hb_mem p) _)
        ((wS r _).smul_mem _ (hb_mem p)))⟩
  have hjac_sum : ∀ (φ : Coord r → PolyFun r), (∀ p, Integrable (φ p) (coordMeasure r)) →
      jac (∑ p, φ p) = ∑ p, jac (φ p) := by
    intro φ hφ
    unfold jac
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact integral_finsetSum _ fun p _ =>
      (integrable_phase_mul_iff _ (hφ p).aestronglyMeasurable).2 (hφ p)
  rw [hleft, hright, hjac_sum _ (fun p => (hL p).1.add (hL p).2),
    hjac_sum _ (fun p => (hR p).1.add (hR p).2), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [jac_add (hL p).1 (hL p).2 (hL p).1.aestronglyMeasurable (hL p).2.aestronglyMeasurable,
    jac_add (hR p).1 (hR p).2 (hR p).1.aestronglyMeasurable (hR p).2.aestronglyMeasurable,
    hterm _ (ha_mem p), hterm _ (hb_mem p), neg_add]

end Langlands.KazhdanPatterson.SeminormBound
