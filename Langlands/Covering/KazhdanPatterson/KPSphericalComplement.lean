import Langlands.Covering.KazhdanPatterson.KPPartialHeckeFactor
import Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerProof
import Langlands.Global.Factors.HeckeCompletedLFunctionNormPower

/-! # The factors complementary to a partial spherical quotient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeEulerProduct
open Langlands.Global.HeckeFunctionalEquation
open LocalFactor.Archimedean LocalFactor.PadicAbelian
open IsDedekindDomain
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The product of the reciprocal local L-factors at the finite places of `S` and at all infinite
places. Multiplying the completed L-function by this product removes these local factors. -/
def kpSphericalComplementDenominator (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (S : Finset (FinitePlace K)) (s : ℂ) : ℂ := by
  classical
  exact ((∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s) *
    ∏ v ∈ S, (1 - coeff χ v s)

theorem differentiable_kpSphericalComplementDenominator (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) (S : Finset (FinitePlace K)) :
    Differentiable ℂ (kpSphericalComplementDenominator χ dR dC S) := by
  classical
  unfold kpSphericalComplementDenominator
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact Differentiable.fun_finsetProd fun v _ => (dR v).lFactor.entire
  · exact Differentiable.fun_finsetProd fun v _ => (dC v).lFactor.entire
  · exact Differentiable.fun_finsetProd fun v _ => (differentiable_const 1).sub (differentiable_coeff χ v)

private theorem norm_coeff_lt_one_of_eq_full_pow {χ : HeckeCharacter K} {k : ℕ}
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k)
    (v : FinitePlace K) {s : ℂ} (hs : 0 < (k : ℝ) + s.re) : ‖coeff χ v s‖ < 1 := by
  have hnorm (x : Ideles K) :
      ‖((χ.onIdeles x : ℂˣ) : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (k : ℝ) := by
    rw [hχ x, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg _), Real.rpow_natCast]
  refine (norm_coeff_le χ (norm_finiteComponent_uniformizer_of_norm_onIdeles hnorm) v s).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg ?_ (neg_neg_of_pos hs))
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- For a norm power, all complementary reciprocal factors are nonzero where the real part of
its exponent after twisting is positive. -/
theorem kpSphericalComplementDenominator_ne_zero_of_eq_full_pow {χ : HeckeCharacter K} {k : ℕ}
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k)
    {dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData}
    {dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData}
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))
    (S : Finset (FinitePlace K)) {s : ℂ} (hs : 0 < (k : ℝ) + s.re) :
    kpSphericalComplementDenominator χ dR dC S s ≠ 0 := by
  classical
  unfold kpSphericalComplementDenominator
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  · change (Complex.Gammaℝ (s + ((dR v).exponent + ((dR v).parity.val : ℂ))))⁻¹ ≠ 0
    refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    rw [exponent_eq_of_isRealCharacterPresentation hχ v.2 (hR v)]
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (dR v).parity.val]
  · change (Complex.Gammaℂ (s + ((dC v).exponent + ((dC v).weight.natAbs : ℂ) / 2)))⁻¹ ≠ 0
    refine inv_ne_zero (Gammaℂ_ne_zero_of_re_pos ?_)
    rw [exponent_eq_of_isComplexCharacterPresentation hχ v.2 (hC v)]
    have hp : 0 ≤ (((dC v).weight.natAbs : ℂ) / 2).re := by
      rw [show (((dC v).weight.natAbs : ℂ) / 2) =
          ((((dC v).weight.natAbs : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      positivity
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  · intro h
    have he := sub_eq_zero.mp h
    simpa [← he] using (norm_coeff_lt_one_of_eq_full_pow hχ v hs)

/-- For an idele norm power, completing the partial spherical quotient introduces a correction
holomorphic and nonzero on the half-plane of positive real exponent. The cross multiplication
holds in a right half-plane independent of the excluded places. -/
theorem exists_kpPartialSphericalFactor_completion_of_eq_full_pow
    {χ : HeckeCharacter K} {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ) {k : ℕ}
    (hχ : ∀ x : Ideles K, ((χ.onIdeles x : ℂˣ) : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k) :
    ∃ (C : Finset (FinitePlace K) → ℂ → ℂ) (B : ℝ),
      (∀ S, DifferentiableOn ℂ (C S) {s : ℂ | 0 < (k : ℝ) + s.re}) ∧
      (∀ S s, 0 < (k : ℝ) + s.re → C S s ≠ 0) ∧
      ∀ S s, B < s.re → Λ s ≠ 0 ∧
        Λ (s + 1) * kpPartialSphericalFactor χ S s = Λ s * C S s := by
  classical
  obtain ⟨-, B₀, dR, dC, hR, hC, hfull⟩ := hΛ
  obtain ⟨B₁, hpartial⟩ := exists_hasProd_lFactor_subtype χ
  obtain ⟨B₂, hratio⟩ := exists_hasProd_kpPartialSphericalFactor χ
  let B := max (max B₀ B₁) (max B₂ 0)
  let D := kpSphericalComplementDenominator χ dR dC
  have hD (S : Finset (FinitePlace K)) : Differentiable ℂ (D S) :=
    differentiable_kpSphericalComplementDenominator χ dR dC S
  have hDne (S : Finset (FinitePlace K)) (s : ℂ) (hs : 0 < (k : ℝ) + s.re) : D S s ≠ 0 :=
    kpSphericalComplementDenominator_ne_zero_of_eq_full_pow hχ hR hC S hs
  have hs₁ (s : ℂ) (hs : 0 < (k : ℝ) + s.re) : 0 < (k : ℝ) + (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  refine ⟨fun S s => D S s / D S (s + 1), B, fun S => ?_, fun S s hs => ?_, ?_⟩
  · exact (hD S).differentiableOn.div ((hD S).comp (by fun_prop)).differentiableOn
      (fun s hs => hDne S (s + 1) (hs₁ s hs))
  · exact div_ne_zero (hDne S s hs) (hDne S (s + 1) (hs₁ s hs))
  have heuler (S : Finset (FinitePlace K)) (t : ℂ) (ht : B < t.re) :
      HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
        lFactor (topologicalData v.1) (χ.finiteComponent v.1) t) (Λ t * D S t) ∧
      Λ t * D S t ≠ 0 := by
    have ht₀ := (le_max_left B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ 0)) |>.trans_lt ht
    have ht₁ := (le_max_right B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ 0)) |>.trans_lt ht
    have htpos : 0 < (k : ℝ) + t.re := by
      have := (le_max_right B₂ 0).trans (le_max_right (max B₀ B₁) (max B₂ 0)) |>.trans_lt ht
      positivity
    obtain ⟨P, hPne, hP⟩ := hpartial (S : Set (FinitePlace K))ᶜ t ht₁
    have he := ((S.hasProd (fun v => lFactor (topologicalData v) (χ.finiteComponent v) t)).mul_compl hP).unique
      (hfull t ht₀)
    let Q := ∏ v ∈ S, (1 - coeff χ v t)
    have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h => by
      have eq := sub_eq_zero.mp h
      simpa [← eq] using norm_coeff_lt_one_of_eq_full_pow hχ v htpos
    rw [show (∏ v ∈ S, lFactor (topologicalData v) (χ.finiteComponent v) t) = Q⁻¹ by
      simp only [Q, lFactor_eq, Finset.prod_inv_distrib]] at he
    have hEq : P = Λ t * D S t := by
      calc P = Q * (Q⁻¹ * P) := (mul_inv_cancel_left₀ hQ P).symm
        _ = Λ t * D S t := by
          rw [he]
          simp only [D, kpSphericalComplementDenominator, Q]
          ring
    rw [← hEq]
    exact ⟨hP, hPne⟩
  intro S s hs
  have hshift : B < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨h₀, h₀ne⟩ := heuler S s hs
  obtain ⟨h₁, h₁ne⟩ := heuler S (s + 1) hshift
  have hb₂ := (le_max_left B₂ 0).trans (le_max_right (max B₀ B₁) (max B₂ 0)) |>.trans_lt hs
  have hquot := (hratio S s hb₂).1.unique ((h₀.div₀ h₁ h₁ne).congr_fun fun v => by
    rw [finiteTateFactor_mul_normPower, finiteTateFactor_mul_normPower, zero_add, add_comm 1 s])
  refine ⟨left_ne_zero_of_mul h₀ne, ?_⟩
  rw [hquot, mul_div_mul_comm, ← mul_assoc, mul_div_cancel₀ _ (left_ne_zero_of_mul h₁ne)]

end Langlands.KazhdanPatterson
