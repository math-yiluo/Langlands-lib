import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisTangentCurves
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Compatibility and central projections of the Harris pairs -/

noncomputable section

open Langlands.Archimedean NormedSpace
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔤" => HarrisLieAlgebra n I
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisPair n I d
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "j" => AlgebraInvolution.unitaryInclusion σ
local notation "ιK" => harrisUnitaryCompactInclusion n I d
local notation "ιL" => harrisUnitaryLieInclusion n I
local notation "pL" => harrisUnitaryLieProjection n I
local notation "Z" => harrisSplitCentralLieGenerator n I

private abbrev matrixPart (g : Gℝ) : M := (g.val.1 : M)
private abbrev multiplierValue (g : Gℝ) : ℝ := (g.val.2 : ℝ)

private theorem matrix_deriv_iff (f : ℝ → Mat) (X : Mat) :
    HasDerivAt f X 0 ↔ ∀ a b, HasDerivAt (fun t => f t a b) (X a b) 0 := by
  constructor
  · intro h a b
    let L := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  · intro h
    let e : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have he : HasDerivAt (fun t a b => f t a b) (fun a b => X a b) (0 : ℝ) :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (h a)
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he

private theorem tangent_matrix {γ : ℝ → Gℝ} {x : 𝔤} (h : IsHarrisTangent n I d γ x) (i : I) :
    HasDerivAt (fun t => matrixPart (γ t) i) (x.matrices i) 0 :=
  (matrix_deriv_iff _ _).mpr (h.2.2 i)

private theorem tangent_multiplier {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) :
    HasDerivAt (fun t => multiplierValue (γ t)) x.factor.re 0 := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h.2.1
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at hr
  exact hr

private theorem tangent_factor_eq {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) : (x.factor.re : ℂ) = x.factor :=
  (tangent_multiplier h).ofReal_comp.unique h.2.1

private theorem matrixPart_one : matrixPart (1 : Gℝ) = 1 := rfl

private theorem multiplierValue_one : multiplierValue (1 : Gℝ) = 1 := rfl

private theorem tangent_mem_harrisRealForm {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) : x ∈ harrisRealForm n I d := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_im, eq_comm] using congrArg Complex.im (tangent_factor_eq h)
  · funext i
    let A : ℝ → Mat := fun t => matrixPart (γ t) i
    let S := signatureAdjoint n (if i = d then n - 1 else n)
    let L := S.linear.toContinuousLinearMap
    have hA : A 0 = 1 := by simp [A, h.1, matrixPart_one]
    have hB := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (tangent_matrix h i)
    have hAB : HasDerivAt (fun t => A t * S (A t))
        (x.matrices i + S (x.matrices i)) 0 := by
      have hd := (tangent_matrix h i).mul hB
      change HasDerivAt (fun t => A t * S (A t))
        (x.matrices i * S (A 0) + A 0 * S (x.matrices i)) 0 at hd
      simpa only [hA, S.apply_one, mul_one, one_mul] using hd
    have he : (fun t => A t * S (A t)) = fun t => multiplierValue (γ t) • (1 : Mat) := by
      funext t
      have he := congrFun (((σ).mem_similitudes_iff (γ t).val).mp (γ t).property) i
      change A t * S (A t) = algebraMap ℝ Mat (multiplierValue (γ t)) at he
      simpa only [Algebra.algebraMap_eq_smul_one] using he
    rw [he] at hAB
    have hc := (tangent_multiplier h).smul_const (1 : Mat)
    exact (hAB.unique hc).trans (Algebra.algebraMap_eq_smul_one _).symm

private theorem tangent_mem_harrisKAlgebra {γ : ℝ → K∞} {x : 𝔤} (h : (P).IsTangent γ x) :
    x ∈ (P).kAlgebra := by
  let J := signatureMatrix n (n - 1)
  have ht : IsHarrisTangent n I d (fun t => (γ t).val) x := h
  have hd := tangent_matrix ht d
  have hf : (fun t => matrixPart (γ t).val d * J) = fun t => J * matrixPart (γ t).val d :=
    funext fun t => harrisKInfinity_commute n I d (γ t).property
  have hleft := hd.mul_const J
  rw [hf] at hleft
  exact hleft.unique (hd.const_mul J)

private theorem matrixPart_inv (g : Gℝ) :
    matrixPart g⁻¹ = (multiplierValue g)⁻¹ • σ (matrixPart g) := by
  have he : σ (matrixPart g) = multiplierValue g • matrixPart g⁻¹ :=
    AlgebraInvolution.apply_of_mem_similitudes g
  rw [he, smul_smul, inv_mul_cancel₀ (Units.ne_zero g.val.2), one_smul]

private theorem tangent_matrix_inv {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) (i : I) :
    HasDerivAt (fun t => matrixPart (γ t)⁻¹ i) (-x.matrices i) 0 := by
  let S := signatureAdjoint n (if i = d then n - 1 else n)
  let L := S.linear.toContinuousLinearMap
  have hν : multiplierValue (γ 0) = 1 := by rw [h.1, multiplierValue_one]
  have hA : matrixPart (γ 0) i = 1 := by rw [h.1, matrixPart_one, Pi.one_apply]
  have hinv := (tangent_multiplier h).inv (show multiplierValue (γ 0) ≠ 0 from
    Units.ne_zero (γ 0).val.2)
  have hB := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (tangent_matrix h i)
  have hd := hinv.smul hB
  have he : x.matrices i + S (x.matrices i) = x.factor.re • (1 : Mat) := by
    have he := congrFun (tangent_mem_harrisRealForm h).2 i
    change x.matrices i + S (x.matrices i) = algebraMap ℝ Mat x.factor.re at he
    simpa only [Algebra.algebraMap_eq_smul_one] using he
  have hderiv : S (x.matrices i) + (-x.factor.re) • (1 : Mat) = -x.matrices i := by
    rw [neg_smul, ← he]
    abel
  change HasDerivAt (fun t => (multiplierValue (γ t))⁻¹ • S (matrixPart (γ t) i))
    ((multiplierValue (γ 0))⁻¹ • S (x.matrices i) +
      (-x.factor.re / multiplierValue (γ 0) ^ 2) • S (matrixPart (γ 0) i)) 0 at hd
  rw [hν, one_pow, div_one, inv_one, hA, S.apply_one, one_smul, hderiv] at hd
  have hf (t : ℝ) : matrixPart (γ t)⁻¹ i =
      (multiplierValue (γ t))⁻¹ • S (matrixPart (γ t) i) :=
    congrFun (matrixPart_inv (γ t)) i
  simpa only [hf] using hd

/-- The similitude coordinate is fixed by the adjoint action. -/
theorem harrisAd_factor (g : Gℝ) (x : 𝔤) : (harrisAd n I d g x).factor = x.factor := by
  rw [harrisAd_apply]
  change 1 * x.factor * 1 = x.factor
  simp

private theorem tangent_conjugate {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) (g : Gℝ) :
    IsHarrisTangent n I d (fun t => g * γ t * g⁻¹) (harrisAd n I d g x) := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · rw [harrisAd_factor]
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using h.2.1
  · intro i
    have he := ((tangent_matrix h i).const_mul (matrixPart g i)).mul_const (matrixPart g⁻¹ i)
    have hd : HasDerivAt (fun t => matrixPart (g * γ t * g⁻¹) i)
        ((harrisAd n I d g x).matrices i) 0 := by
      rw [matrices_harrisAd]
      exact he
    exact (matrix_deriv_iff _ _).mp hd

private theorem hasDerivAt_harrisAd [Fintype I] {γ : ℝ → Gℝ} {x : 𝔤}
    (h : IsHarrisTangent n I d γ x) (y : 𝔤) (ℓ : 𝔤 →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (harrisAd n I d (γ t) y)) (ℓ ⁅x, y⁆) 0 := by
  have hm (i : I) : HasDerivAt (fun t => (harrisAd n I d (γ t) y).matrices i)
      ((⁅x, y⁆ : 𝔤).matrices i) 0 := by
    have hd := ((tangent_matrix h i).mul_const (y.matrices i)).mul (tangent_matrix_inv h i)
    have hA : matrixPart (γ 0) i = 1 := by rw [h.1, matrixPart_one, Pi.one_apply]
    have hAi : matrixPart (γ 0)⁻¹ i = 1 := by rw [h.1, inv_one, matrixPart_one, Pi.one_apply]
    simp only [hA, hAi, mul_one, one_mul, mul_neg] at hd
    simp only [matrices_harrisAd, HarrisLieAlgebra.matrices_lie, Pi.sub_apply]
    exact hd
  have hfactor : (⁅x, y⁆ : 𝔤).factor = 0 := by
    change x.factor * y.factor - y.factor * x.factor = 0
    rw [mul_comm, sub_self]
  have hc : HasDerivAt (fun t => (harrisAd n I d (γ t) y).factor)
      ((⁅x, y⁆ : 𝔤).factor) 0 := by
    simpa only [harrisAd_factor, hfactor] using hasDerivAt_const (0 : ℝ) y.factor
  have hd := hc.prodMk (hasDerivAt_pi.mpr hm)
  let l : (ℂ × M) →ₗ[ℂ] ℂ := ℓ
  let L := l.toContinuousLinearMap.restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

private theorem harrisRealForm_lie {x y : 𝔤} (hx : x ∈ harrisRealForm n I d)
    (hy : y ∈ harrisRealForm n I d) : ⁅x, y⁆ ∈ harrisRealForm n I d := by
  let a := x.matrices
  let b := y.matrices
  change (x.factor * y.factor - y.factor * x.factor).im = 0 ∧
    a * b - b * a + σ (a * b - b * a) =
      algebraMap ℝ M (x.factor * y.factor - y.factor * x.factor).re
  rw [mul_comm x.factor y.factor, sub_self]
  refine ⟨rfl, ?_⟩
  simpa only [Complex.zero_re, map_zero] using (σ).commutator_add_apply hx.2 hy.2

private theorem harrisLieConjugation_mem_kAlgebra {x : 𝔤} (hx : x ∈ (P).kAlgebra) :
    harrisLieConjugation n I d x ∈ (P).kAlgebra := by
  let J := signatureMatrix n (n - 1)
  let S := signatureAdjoint n (n - 1)
  have hJ : S J = J := by
    change signatureAdjoint n (n - 1) (signatureMatrix n (n - 1)) = _
    rw [signatureMatrix, signatureAdjoint_diagonal]
    apply congrArg Matrix.diagonal
    funext a
    split_ifs <;> simp
  have hx' : x.matrices d * J = J * x.matrices d := hx
  have hs := congrArg (fun A : Mat => S A) hx'
  simp only [AlgebraInvolution.apply_mul, hJ] at hs
  change (harrisLieConjugation n I d x).matrices d * J = J * (harrisLieConjugation n I d x).matrices d
  rw [harrisLieConjugation_matrices]
  change (star x.factor • (1 : Mat) - signatureAdjoint n (if d = d then n - 1 else n)
    (x.matrices d)) * J = J * (star x.factor • (1 : Mat) -
      signatureAdjoint n (if d = d then n - 1 else n) (x.matrices d))
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  exact congrArg (fun a : Mat => star x.factor • J - a) hs.symm

private theorem tangent_of_mem_kAlgebra_realForm {x : 𝔤} (hk : x ∈ (P).kAlgebra)
    (hr : x ∈ harrisRealForm n I d) : ∃ γ : ℝ → K∞, (P).IsTangent γ x := by
  refine ⟨fun t => ⟨harrisExpCurve x hr t, mem_harrisKInfinity_of_commute d ?_⟩,
    isHarrisTangent_harrisExpCurve x hr⟩
  rw [harrisExpCurve_matrices]
  let J := signatureUnit n (n - 1)
  have hx : Commute (x.matrices d) (J : Mat) := hk
  have ht := hx.smul_left t
  have he : (J : Mat) * (t • x.matrices d) * (↑J⁻¹ : Mat) = t • x.matrices d := by
    rw [← ht.eq, mul_assoc, J.mul_inv, mul_one]
  have h := Matrix.exp_units_conj J (t • x.matrices d)
  rw [he] at h
  have h' := congrArg (fun A : Mat => A * (J : Mat)) h
  change exp (t • x.matrices d) * (J : Mat) = (J : Mat) * exp (t • x.matrices d)
  simpa only [mul_assoc, J.inv_mul, mul_one] using h'

private theorem kAlgebra_le_span_harrisTangent (x : 𝔤) (hx : x ∈ (P).kAlgebra) :
    x ∈ Submodule.span ℂ {y : 𝔤 | ∃ γ : ℝ → K∞, (P).IsTangent γ y} := by
  let s := harrisLieConjugation n I d
  have hs : s (s x) = x := harrisLieConjugation_involutive (d := d) x
  have hk := harrisLieConjugation_mem_kAlgebra hx
  have hr₁ : x + s x ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (x + s x) = _
    rw [map_add, hs, add_comm]
  have hr₂ : Complex.I • (x - s x) ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (Complex.I • (x - s x)) = _
    rw [map_smulₛₗ, map_sub, hs, show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have he : x = (1 / 2 : ℂ) • (x + s x) +
      (-Complex.I / 2) • (Complex.I • (x - s x)) := by
    rw [smul_smul, div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg, smul_add, smul_sub]
    module
  rw [he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (tangent_of_mem_kAlgebra_realForm ((P).kAlgebra.add_mem hx hk) hr₁)))
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (tangent_of_mem_kAlgebra_realForm ((P).kAlgebra.smul_mem _ ((P).kAlgebra.sub_mem hx hk)) hr₂)))

set_option maxHeartbeats 1000000 in
/-- The finite-index Harris similitude pair satisfies the compatibility laws. -/
theorem harrisPair_isCompatible [Fintype I] : (P).IsCompatible where
  zero_mem_realForm := by
    rw [show (P).realForm = harrisRealForm n I d from rfl, harrisRealForm_iff_conjugation_eq, map_zero]
  add_mem_realForm := by
    intro x hx y hy
    change x + y ∈ harrisRealForm n I d
    rw [harrisRealForm_iff_conjugation_eq, map_add,
      (harrisRealForm_iff_conjugation_eq x).mp hx, (harrisRealForm_iff_conjugation_eq y).mp hy]
  smul_mem_realForm := by
    intro r x hx
    change (r : ℂ) • x ∈ harrisRealForm n I d
    rw [harrisRealForm_iff_conjugation_eq, map_smulₛₗ, (harrisRealForm_iff_conjugation_eq x).mp hx]
    congr 1
    exact Complex.conj_ofReal r
  lie_mem_realForm := fun _ hx _ hy => harrisRealForm_lie hx hy
  span_realForm := harrisRealForm_span
  eq_zero_of_I_smul_mem_realForm := by
    intro x hx hi
    have he := (harrisRealForm_iff_conjugation_eq (Complex.I • x)).mp hi
    rw [map_smulₛₗ, (harrisRealForm_iff_conjugation_eq x).mp hx,
      show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul] at he
    refine (smul_eq_zero.mp he).resolve_left ?_
    intro h
    have h' := congrArg Complex.im h
    norm_num at h'
  ad_mem_realForm := fun k x hx =>
    tangent_mem_harrisRealForm (tangent_conjugate (isHarrisTangent_harrisExpCurve x hx) k.val)
  tangent_zero := by
    intro γ x h
    change IsHarrisTangent n I d (fun t => (γ t).val) x at h
    exact Subtype.ext h.1
  tangent_mem_kAlgebra := fun _ _ h => tangent_mem_harrisKAlgebra h
  tangent_mem_realForm := by
    intro γ x h
    change IsHarrisTangent n I d (fun t => (γ t).val) x at h
    exact tangent_mem_harrisRealForm h
  kAlgebra_le_span_tangent := kAlgebra_le_span_harrisTangent
  tangent_conj := by
    intro γ x h k
    change IsHarrisTangent n I d (fun t => (γ t).val) x at h
    exact tangent_conjugate h k.val
  hasDerivAt_ad := by
    intro γ x h y ℓ
    change IsHarrisTangent n I d (fun t => (γ t).val) x at h
    exact hasDerivAt_harrisAd h y ℓ

/-- The group projection removes a positive central scalar from an actual stabilizer element. -/
theorem harrisKInfinity_scalar_mul_projection (hn : 0 < n) (k : K∞) :
    harrisSplitCentralScalar n I d (harrisAbsMultiplierRoot n I d k.val) *
      (ιK (harrisKInfinityUnitaryProjection n I d hn k)).val = k.val := by
  change _ * j (harrisKInfinityUnitaryProjection n I d hn k).val = _
  rw [harrisKInfinityUnitaryProjection_inclusion, mul_inv_cancel_left]

omit [DecidableEq I] in
/-- The Lie projection removes `c/2` times the split central generator. -/
theorem harrisUnitaryLieInclusion_add_scalar (x : 𝔤) :
    ιL (pL x) + (x.factor / 2) • Z = x := by
  apply HarrisLieAlgebra.ext
  · change 0 + (x.factor / 2) * 2 = x.factor
    rw [zero_add, div_mul_cancel₀ _ (by norm_num)]
  · change x.matrices - (x.factor / 2) • (1 : M) + (x.factor / 2) • 1 = x.matrices
    exact sub_add_cancel _ _

/-- The split central line is contained in the stabilizer Lie algebra. -/
theorem harrisSplitCentralLieGenerator_mem_kAlgebra : Z ∈ (P).kAlgebra := by
  change (1 : Mat) * signatureMatrix n (n - 1) = signatureMatrix n (n - 1) * 1
  simp

/-- The Lie projection maps the stabilizer Lie algebra to the norm-one compact Lie algebra. -/
theorem harrisUnitaryLieProjection_mem_kAlgebra {x : 𝔤} (hx : x ∈ (P).kAlgebra) :
    pL x ∈ (Pc).kAlgebra := by
  change ιL (pL x) ∈ (P).kAlgebra
  have he := harrisUnitaryLieInclusion_add_scalar x
  have he' : ιL (pL x) = x - (x.factor / 2) • Z := eq_sub_of_add_eq he
  rw [he']
  exact (P).kAlgebra.sub_mem hx ((P).kAlgebra.smul_mem _ harrisSplitCentralLieGenerator_mem_kAlgebra)

private theorem unitary_realForm_iff (y : 𝔤¹) : y ∈ (Pc).realForm ↔ ιL y ∈ (P).realForm := by
  change (y.matrices + σ y.matrices = 0) ↔ (0 : ℂ).im = 0 ∧
    y.matrices + σ y.matrices = algebraMap ℝ M (0 : ℂ).re
  simp

/-- The Lie projection carries the similitude real form into the unitary real form. -/
theorem harrisUnitaryLieProjection_mem_realForm {x : 𝔤} (hx : x ∈ (P).realForm) :
    pL x ∈ (Pc).realForm := by
  have hc : (x.factor.re : ℂ) = x.factor := by
    apply Complex.ext <;> simp [hx.1]
  have hs : (x.factor / 2) • (1 : M) = (x.factor.re / 2 : ℝ) • (1 : M) := by
    change (x.factor / 2) • (1 : M) = ((x.factor.re / 2 : ℝ) : ℂ) • (1 : M)
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, hc]
  change x.matrices - (x.factor / 2) • (1 : M) +
    σ (x.matrices - (x.factor / 2) • (1 : M)) = 0
  rw [hs, map_sub]
  change x.matrices - (x.factor.re / 2 : ℝ) • (1 : M) +
    (σ x.matrices - σ ((x.factor.re / 2 : ℝ) • (1 : M))) = 0
  rw [(σ).apply_smul, (σ).apply_one]
  calc
    _ = x.matrices + σ x.matrices -
        ((x.factor.re / 2 : ℝ) • (1 : M) + (x.factor.re / 2 : ℝ) • (1 : M)) := by abel
    _ = 0 := by
      rw [hx.2, Algebra.algebraMap_eq_smul_one, ← add_smul]
      have he : x.factor.re / 2 + x.factor.re / 2 = x.factor.re := by ring
      rw [he, sub_self]

private theorem harrisAd_scalar (r : ℝˣ) (x : 𝔤) :
    harrisAd n I d (harrisSplitCentralScalar n I d r) x = x := by
  apply HarrisLieAlgebra.ext (harrisAd_factor _ _)
  rw [matrices_harrisAd, ← map_inv (harrisSplitCentralScalar n I d)]
  change algebraMap ℝ M (r : ℝ) * x.matrices * algebraMap ℝ M ((r⁻¹ : ℝˣ) : ℝ) = _
  rw [Algebra.commutes, mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one, mul_one]

/-- The Lie projection intertwines the adjoint actions through the compact projection. -/
theorem harrisUnitaryLieProjection_ad (hn : 0 < n) (k : K∞) (x : 𝔤) :
    pL ((P).ad k x) = (Pc).ad (harrisKInfinityUnitaryProjection n I d hn k) (pL x) := by
  let u := harrisKInfinityUnitaryProjection n I d hn k
  let g := j u.val
  have had : harrisAd n I d k.val x = harrisAd n I d g x := by
    conv_lhs => rw [← harrisKInfinity_scalar_mul_projection hn k]
    rw [map_mul, Module.End.mul_apply, harrisAd_scalar]
    rfl
  apply HarrisUnitaryLieAlgebra.ext
  change (harrisAd n I d k.val x).matrices - ((harrisAd n I d k.val x).factor / 2) • (1 : M) =
    (HarrisUnitaryGroup.adjoint n I d u.val (pL x)).matrices
  rw [had, harrisAd_factor, matrices_harrisAd, HarrisUnitaryGroup.adjoint_apply]
  let a := (σ).underlyingUnit g
  change (a : M) * x.matrices * (↑a⁻¹ : M) - (x.factor / 2) • (1 : M) =
    (a : M) * (x.matrices - (x.factor / 2) • (1 : M)) * (↑a⁻¹ : M)
  rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, a.mul_inv]

/-- The square-root character has derivative `c/2` on a stabilizer tangent with multiplier
coordinate `c`. -/
theorem harrisRoot_hasDerivAt (hn : 0 < n) {γ : ℝ → K∞} {x : 𝔤} (h : (P).IsTangent γ x) :
    HasDerivAt (fun t => (harrisAbsMultiplierRoot n I d (γ t).val : ℝ)) (x.factor.re / 2) 0 := by
  change IsHarrisTangent n I d (fun t => (γ t).val) x at h
  have hg0 : (γ 0).val = (1 : Gℝ) := h.1
  have hν : multiplierValue (γ 0).val = 1 := by rw [hg0, multiplierValue_one]
  have hd := (tangent_multiplier h).sqrt (show multiplierValue (γ 0).val ≠ 0 from
    Units.ne_zero (γ 0).val.val.2)
  simp only [hν, Real.sqrt_one, mul_one] at hd
  have he (t : ℝ) : (harrisAbsMultiplierRoot n I d (γ t).val : ℝ) =
      √(multiplierValue (γ t).val) := by
    change √|multiplierValue (γ t).val| = _
    rw [abs_of_pos (show 0 < multiplierValue (γ t).val from
      harrisKInfinity_multiplier_pos n I d hn (γ t))]
  simpa only [he] using hd

/-- Normalizing the compact curve differentiates to the norm-one Lie projection. -/
theorem harrisUnitaryTangent_projection (hn : 0 < n) {γ : ℝ → K∞} {x : 𝔤}
    (h : (P).IsTangent γ x) :
    (Pc).IsTangent (fun t => harrisKInfinityUnitaryProjection n I d hn (γ t)) (pL x) := by
  have ht : IsHarrisTangent n I d (fun t => (γ t).val) x := h
  let R (t : ℝ) : ℝ := (harrisAbsMultiplierRoot n I d (γ t).val : ℝ)
  have hzero : γ 0 = 1 := Subtype.ext ht.1
  have hR : R 0 = 1 := by simp [R, hzero]
  have hinv := (harrisRoot_hasDerivAt hn h).inv (show R 0 ≠ 0 by rw [hR]; exact one_ne_zero)
  refine ⟨by simp [hzero], ?_⟩
  intro i
  have hA : matrixPart (γ 0).val i = 1 := by rw [hzero]; rfl
  have hd := hinv.smul (tangent_matrix ht i)
  change HasDerivAt (fun t => (R t)⁻¹ • matrixPart (γ t).val i)
    ((R 0)⁻¹ • x.matrices i + (-(x.factor.re / 2) / R 0 ^ 2) • matrixPart (γ 0).val i) 0 at hd
  have he : x.matrices i + (-(x.factor.re / 2) : ℝ) • (1 : Mat) = (pL x).matrices i := by
    change x.matrices i + ((-(x.factor.re / 2) : ℝ) : ℂ) • (1 : Mat) =
      x.matrices i - (x.factor / 2) • (1 : Mat)
    rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, tangent_factor_eq ht,
      neg_smul, sub_eq_add_neg]
  rw [hR, one_pow, div_one, inv_one, hA, one_smul, he] at hd
  have hf (t : ℝ) : ((harrisKInfinityUnitaryProjection n I d hn (γ t)).val.val : M) i =
      (R t)⁻¹ • matrixPart (γ t).val i := by
    change matrixPart (j (harrisKInfinityUnitaryProjection n I d hn (γ t)).val) i = _
    rw [harrisKInfinityUnitaryProjection_inclusion, ← map_inv (harrisSplitCentralScalar n I d)]
    change (algebraMap ℝ M (((harrisAbsMultiplierRoot n I d (γ t).val)⁻¹ : ℝˣ) : ℝ) *
      matrixPart (γ t).val) i = _
    simp only [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, Pi.smul_apply,
      Units.val_inv_eq_inv_val, R]
  simpa only [hf] using (matrix_deriv_iff _ _).mp hd

private theorem unitary_tangent_iff (γ : ℝ → Kc) (y : 𝔤¹) :
    (Pc).IsTangent γ y ↔ (P).IsTangent (fun t => ιK (γ t)) (ιL y) := by
  change IsHarrisUnitaryTangent (fun t => (γ t).val) y ↔
    IsHarrisTangent n I d (fun t => j (γ t).val) (ιL y)
  constructor
  · intro h
    refine ⟨by change j (γ 0).val = 1; rw [show (γ 0).val = 1 from h.1, map_one], ?_, h.2⟩
    change HasDerivAt (fun _ : ℝ => ((1 : ℝ) : ℂ)) 0 0
    exact hasDerivAt_const (0 : ℝ) _
  · intro h
    refine ⟨?_, h.2.2⟩
    exact Subtype.ext (congrArg (fun g : Gℝ => g.val.1) h.1)

private theorem unitary_inclusion_ad (k : Kc) (x : 𝔤¹) :
    ιL ((Pc).ad k x) = (P).ad (ιK k) (ιL x) :=
  harrisUnitaryLieInclusion_ad n I d k.val x

/-- The finite-index norm-one Harris pair satisfies the compatibility laws. -/
theorem harrisUnitaryStabilizerPair_isCompatible [Fintype I] (hn : 0 < n) : (Pc).IsCompatible := by
  have hc : (P).IsCompatible := harrisPair_isCompatible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (unitary_realForm_iff _).mpr
    rw [map_zero]
    exact hc.zero_mem_realForm
  · intro x hx y hy
    apply (unitary_realForm_iff _).mpr
    rw [map_add]
    exact hc.add_mem_realForm _ ((unitary_realForm_iff x).mp hx) _ ((unitary_realForm_iff y).mp hy)
  · intro r x hx
    apply (unitary_realForm_iff _).mpr
    rw [map_smul]
    exact hc.smul_mem_realForm r _ ((unitary_realForm_iff x).mp hx)
  · intro x hx y hy
    apply (unitary_realForm_iff _).mpr
    rw [LieHom.map_lie]
    exact hc.lie_mem_realForm _ ((unitary_realForm_iff x).mp hx) _ ((unitary_realForm_iff y).mp hy)
  · apply eq_top_iff.mpr
    intro x _
    have hx : ιL x ∈ Submodule.span ℂ (P).realForm := by rw [hc.span_realForm]; trivial
    have hpx : pL (ιL x) ∈ Submodule.span ℂ (Pc).realForm := by
      refine Submodule.span_induction
        (p := fun y _ => pL y ∈ Submodule.span ℂ (Pc).realForm) ?_ ?_ ?_ ?_ hx
      · exact fun y hy => Submodule.subset_span (harrisUnitaryLieProjection_mem_realForm hy)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro y z _ _ hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
      · intro a y _ hy
        rw [map_smul]
        exact Submodule.smul_mem _ _ hy
    simpa only [harrisUnitaryLieProjection_inclusion] using hpx
  · intro x hx hi
    have he := hc.eq_zero_of_I_smul_mem_realForm _ ((unitary_realForm_iff x).mp hx) (by
      rw [← map_smul]; exact (unitary_realForm_iff _).mp hi)
    simpa using congrArg pL he
  · intro k x hx
    apply (unitary_realForm_iff _).mpr
    rw [unitary_inclusion_ad]
    exact hc.ad_mem_realForm _ _ ((unitary_realForm_iff x).mp hx)
  · intro γ x hx
    change IsHarrisUnitaryTangent (fun t => (γ t).val) x at hx
    exact Subtype.ext hx.1
  · intro γ x hx
    exact hc.tangent_mem_kAlgebra _ _ ((unitary_tangent_iff γ x).mp hx)
  · intro γ x hx
    exact (unitary_realForm_iff x).mpr (hc.tangent_mem_realForm _ _ ((unitary_tangent_iff γ x).mp hx))
  · intro x hx
    have hs := hc.kAlgebra_le_span_tangent (ιL x) hx
    let T := Submodule.span ℂ {y : 𝔤¹ | ∃ γ : ℝ → Kc, (Pc).IsTangent γ y}
    have hp : pL (ιL x) ∈ T := by
      refine Submodule.span_induction (p := fun y _ => pL y ∈ T) ?_ ?_ ?_ ?_ hs
      · rintro y ⟨γ, hγ⟩
        exact Submodule.subset_span ⟨_, harrisUnitaryTangent_projection hn hγ⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro y z _ _ hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
      · intro a y _ hy
        rw [map_smul]
        exact Submodule.smul_mem _ _ hy
    simpa only [harrisUnitaryLieProjection_inclusion] using hp
  · intro γ x hx k
    apply (unitary_tangent_iff _ _).mpr
    rw [unitary_inclusion_ad]
    simpa only [map_mul, map_inv] using
      hc.tangent_conj _ _ ((unitary_tangent_iff γ x).mp hx) (ιK k)
  · intro γ x hx y ℓ
    have h := hc.hasDerivAt_ad _ _ ((unitary_tangent_iff γ x).mp hx) (ιL y)
      (ℓ.comp (pL).toLinearMap)
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, ← unitary_inclusion_ad,
      ← LieHom.map_lie, harrisUnitaryLieProjection_inclusion] at h
    exact h

end Langlands.Shimura
