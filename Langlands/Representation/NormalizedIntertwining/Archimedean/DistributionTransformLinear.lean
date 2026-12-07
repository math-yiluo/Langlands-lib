import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformFlat

/-!
# Linearity of the distribution transforms of one block

The distribution transform `distributionTransform F D c ν` of the module
`PrincipalSeriesDistributionQuotient` commutes with right translations, and for finite measures
it is linear on smooth functions. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {n : ℕ}

/-- Right translates of smooth functions are smooth. -/
theorem contMDiff_rightTranslation {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear n F) :
    ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f) :=
  hf.comp contMDiff_mul_right

variable [MeasurableSpace (unitaryCompact F n)] {r : ℕ}
  (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
  (ν : Fin r → Measure (unitaryCompact F n))

/-- The distribution transform commutes with right translations. -/
theorem distributionTransform_rightTranslation (y : Langlands.GeneralLinear n F)
    (f : Langlands.GeneralLinear n F → ℂ) :
    distributionTransform F D c ν
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) y f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) y
        (distributionTransform F D c ν f) := by
  funext g
  have e : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) y f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) (g * y) f := by
    funext z
    change f (z * g * y) = f (z * (g * y))
    rw [mul_assoc]
  change ∑ j, c j * ∫ k, iteratedRightDerivative F (D j)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) y f))
      (k : Langlands.GeneralLinear n F) ∂(ν j) =
    ∑ j, c j * ∫ k, iteratedRightDerivative F (D j)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) (g * y) f)
      (k : Langlands.GeneralLinear n F) ∂(ν j)
  rw [e]

variable [BorelSpace (unitaryCompact F n)]

/-- The integrands of the distribution transform of a smooth function are integrable for
finite measures. -/
theorem integrable_distributionIntegrand (μ : Measure (unitaryCompact F n)) [IsFiniteMeasure μ]
    (Xs : List (Matrix (Fin n) (Fin n) F)) {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (g : Langlands.GeneralLinear n F) :
    Integrable (fun k : unitaryCompact F n => iteratedRightDerivative F Xs
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f)
        (k : Langlands.GeneralLinear n F)) μ := by
  have := compactSpace_unitaryCompact (F := F) n
  have hc : Continuous fun k : unitaryCompact F n => iteratedRightDerivative F Xs
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f)
      (k : Langlands.GeneralLinear n F) :=
    (continuous_iteratedRightDerivative_rightTranslation hf Xs).comp
      (continuous_const.prodMk continuous_subtype_val)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The distribution transform is additive on smooth functions. -/
theorem distributionTransform_add (hν : ∀ j, IsFiniteMeasure (ν j))
    {f₁ f₂ : Langlands.GeneralLinear n F → ℂ} (hf₁ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f₂) :
    distributionTransform F D c ν (f₁ + f₂) =
      distributionTransform F D c ν f₁ + distributionTransform F D c ν f₂ := by
  funext g
  simp only [distributionTransform, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, iteratedRightDerivative_add (contMDiff_rightTranslation hf₁ g)
    (contMDiff_rightTranslation hf₂ g)]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_distributionIntegrand (ν j) (D j) hf₁ g)
    (integrable_distributionIntegrand (ν j) (D j) hf₂ g), mul_add]

omit [BorelSpace (unitaryCompact F n)] in
/-- The distribution transform is homogeneous on smooth functions. -/
theorem distributionTransform_smul {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (a : ℂ) :
    distributionTransform F D c ν (a • f) = a • distributionTransform F D c ν f := by
  funext g
  simp only [distributionTransform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, iteratedRightDerivative_smul (contMDiff_rightTranslation hf g)]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

/-- The distribution transform of a finite linear combination of smooth functions. -/
theorem distributionTransform_sum (hν : ∀ j, IsFiniteMeasure (ν j)) {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (w : ι → Langlands.GeneralLinear n F → ℂ)
    (hw : ∀ q, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (w q)) :
    distributionTransform F D c ν (∑ q ∈ s, a q • w q) =
      ∑ q ∈ s, a q • distributionTransform F D c ν (w q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := distributionTransform_smul D c ν
      (contMDiff_const (c := (0 : ℂ)) : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞
        (fun _ : Langlands.GeneralLinear n F => (0 : ℂ))) 0
    simp only [zero_smul] at h0
    simpa using h0
  | insert q s hq ih =>
    have hsm : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (∑ q ∈ s, a q • w q) := by
      have : (∑ q ∈ s, a q • w q) = fun x => ∑ q ∈ s, a q * w q x := by
        funext x
        simp [Finset.sum_apply]
      rw [this]
      exact contMDiff_finsetSum fun q _ => (ContinuousLinearMap.mul ℝ ℂ (a q)).contMDiff.comp (hw q)
    have hq' : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (a q • w q) := by
      have : a q • w q = fun x => a q * w q x := rfl
      rw [this]
      exact (ContinuousLinearMap.mul ℝ ℂ (a q)).contMDiff.comp (hw q)
    rw [Finset.sum_insert hq, Finset.sum_insert hq, distributionTransform_add D c ν hν hq' hsm,
      distributionTransform_smul D c ν (hw q), ih]

end Langlands.NormalizedIntertwining.Archimedean
