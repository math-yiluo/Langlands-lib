import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFiniteFactor
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphy in the half-plane of absolute convergence -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

private theorem one_le_localAbsoluteValue_diagonal (c : KPGaussModulus K S n) :
    1 ≤ kpGaussLocalAbsoluteValue (kpGaussLocalPowerDiagonal ⟨c.val, c.property.2⟩) := by
  rw [KPRankTwoGaussSummability.kpGaussLocalAbsoluteValue_diagonal]
  exact Finset.one_le_prod₀ fun v _ =>
    one_le_pow₀ (one_le_two.trans (KPRankTwoGaussSummability.two_le_residueNorm v))

variable [NeZero n]

/-- The norm-twisted sum of Gauss coefficients before multiplication by the finite
Hecke factor. -/
def kpGaussUnnormalizedDirichletSeriesNormTwist (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : R[K, S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) (s : ℂ) : ℂ :=
  ∑' c : KPGaussModulusClass K S n,
    kpGaussDirichletTerm hζ ε ψ X φ T c *
      kpGaussLocalNormTwist (kpGaussLocalPowerDiagonal ⟨c.out.val, c.out.property.2⟩) s

variable [NumberField.IsTotallyComplex K] [IsPrincipalIdealRing R[K, S]]

/-- The unnormalized sum is holomorphic where the twisted absolute exponent
exceeds `3/2`. -/
theorem analyticAt_kpGaussUnnormalizedDirichletSeriesNormTwist
    (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[K, S]) (hX : X ≠ 0) {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) (T : KPGaussRepresentativeFamily ψ S n X)
    {s : ℂ} (hs : (3 : ℝ) / 2 < σ + s.re) :
    AnalyticAt ℂ (kpGaussUnnormalizedDirichletSeriesNormTwist hζ ε ψ X φ T) s := by
  let r : ℝ := ((3 : ℝ) / 2 - σ + s.re) / 2
  have hr : (3 : ℝ) / 2 < σ + r := by dsimp [r]; linarith
  have hrs : r < s.re := by dsimp [r]; linarith
  let term (c : KPGaussModulusClass K S n) (z : ℂ) : ℂ :=
    kpGaussDirichletTerm hζ ε ψ X φ T c *
      kpGaussLocalNormTwist (kpGaussLocalPowerDiagonal ⟨c.out.val, c.out.property.2⟩) z
  have hSum : Summable (fun c => ‖term c (r : ℂ)‖) := by
    have h := (kpRankTwoGaussDirichletConvergence K n hζ S htame (φ.normTwist (r : ℂ))).2.2
      ε hε ψ hψ X hX T (σ + (r : ℂ).re) (hφ.normTwist _) (by simpa only [Complex.ofReal_re] using hr)
    simpa only [term, kpGaussDirichletTerm_normTwist] using h
  have hOpen : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiff : DifferentiableOn ℂ (fun z => ∑' c, term c z) {z : ℂ | r < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hSum (fun c => ?_) hOpen ?_
    · unfold term kpGaussLocalNormTwist
      fun_prop
    · intro c z hz
      change r < z.re at hz
      simp only [term, kpGaussLocalNormTwist, norm_mul, Complex.norm_exp, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz.le)
        (Real.log_nonneg (one_le_localAbsoluteValue_diagonal c.out)))
  exact hDiff.analyticAt (hOpen.mem_nhds hrs)

/-- The normalized series is holomorphic on the same half-plane as the
unnormalized sum. -/
theorem analyticAt_kpGaussDirichletSeriesNormTwist
    (hζ : (primitiveRoots n K).Nonempty)
    (htame : ∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X : R[K, S]) (hX : X ≠ 0) {φ : KPGaussSeriesCharacter K S n} {σ : ℝ}
    (hφ : φ.HasAbsoluteExponent σ) (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ})
    {s : ℂ} (hs : (3 : ℝ) / 2 < σ + s.re) :
    AnalyticAt ℂ (kpGaussDirichletSeriesNormTwist hζ ε ψ X φ T χ) s :=
  (analyticAt_kpGaussUnnormalizedDirichletSeriesNormTwist hζ htame ε hε ψ hψ X hX hφ T hs).mul
    (kpGaussFiniteHeckeLFunction_on_normLine hφ χ.property (by linarith)).1

end Langlands.KazhdanPatterson
