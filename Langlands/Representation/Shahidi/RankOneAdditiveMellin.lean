import Langlands.Representation.Shahidi.RankOneCoefficientCharacter
import Langlands.Representation.Shahidi.EqualRankAdditiveKernel
import Langlands.LocalFactor.Abelian.TateGaussLattice

/-! # The rank-one additive Mellin kernel -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "G" => GeneralLinear 1 F.Carrier
local notation "Mat" => Matrix (Fin 1) (Fin 1) F.Carrier

/-- In additive coordinates the rank-one Mellin kernel is the Tate weight
with exponent `s - 1`. Its value at zero is zero. -/
abbrev rankOneAdditiveMellinKernel (χ : Quasicharacter F.Carrier) (s : ℂ) : F.Carrier → ℂ :=
  zetaIntegrand T (fun _ => 1) χ s

private theorem inverse_abs_mul_cpow {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (r : ℂ)⁻¹ * (r : ℂ) ^ s = Complex.exp ((s - 1) * (Real.log r : ℂ)) := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr₀, ← Complex.ofReal_log hr.le]
  have h : (r : ℂ) = Complex.exp (Complex.log (r : ℂ)) := (Complex.exp_log hr₀).symm
  conv_lhs =>
    lhs
    rw [h, ← Complex.exp_neg]
  rw [← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log hr.le]
  ring

set_option maxHeartbeats 1600000 in
/-- The determinant-density kernel of a rank-one determinant character is
the Tate weight evaluated at the single matrix entry. -/
theorem equalRankExchangeAdditiveKernel_rankOne_character
    (χ : Quasicharacter F.Carrier) (s : ℂ) (X : Mat) :
    equalRankExchangeAdditiveKernel F 0
      (fun g : G => ((T).determinantComplexPower 1 s g : ℂ) * (χ (determinant g) : ℂ)) X =
        rankOneAdditiveMellinKernel F χ s (X 0 0) := by
  by_cases hX : X ∈ Set.range (Units.val : G → Mat)
  · obtain ⟨g, rfl⟩ := hX
    have hg : (determinant g : F.Carrier) = g.val 0 0 := Matrix.det_fin_one g.val
    have hx : g.val 0 0 ≠ 0 := hg ▸ (determinant g).ne_zero
    have ha : Units.mk0 (g.val 0 0) hx = determinant g := Units.ext hg.symm
    have hd : (equalRankDeterminantDensity F 0 g : ℝ) = (T).normalizedAbs (g.val 0 0) := by
      simp only [equalRankDeterminantDensity, Nat.zero_add, pow_one,
        PadicField.TopologicalData.normalizedAbsHom_coe]
      exact congrArg (T).normalizedAbs hg
    rw [equalRankExchangeAdditiveKernel_apply, (T).determinantComplexPower_apply,
      (T).determinantNorm_coe, hg]
    simp only [NNReal.smul_def, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_inv, hd,
      rankOneAdditiveMellinKernel, zetaIntegrand, ite_eq_right hx, characterExtension,
      dite_eq_right hx, one_mul, ha]
    rw [← mul_assoc, inverse_abs_mul_cpow ((T).normalizedAbs_pos hx), mul_comm]
  · have hx : X 0 0 = 0 := by
      by_contra hx
      apply hX
      exact (Matrix.isUnit_iff_isUnit_det X).2 (by
        rw [Matrix.det_fin_one]
        exact isUnit_iff_ne_zero.mpr hx)
    rw [equalRankExchangeAdditiveKernel_of_singular F 0 _ hX, hx]
    simp [rankOneAdditiveMellinKernel, zetaIntegrand]

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear 1 F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear 1 F.Carrier) V₂)

set_option maxHeartbeats 1600000 in
/-- The additive kernel of two scalar inducing representations depends on
their character ratio. The vectors are normalized by the two forms. -/
theorem equalRankExchangeAdditiveKernel_rankOne
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (χ : Quasicharacter F.Carrier) (hχ : ∀ a, χ a = ω₁ a / ω₂ a)
    (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (v₁ : V₁) (v₂ : V₂) (hℓ₁ : ℓ₁ v₁ = 1) (hℓ₂ : ℓ₂ v₂ = 1) (X : Mat) :
    equalRankExchangeAdditiveKernel F 0
      (equalRankExchangeMellinKernel F 0 π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂) X =
        rankOneAdditiveMellinKernel F χ s (X 0 0) := by
  have he : equalRankExchangeMellinKernel F 0 π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ =
      fun g : G => ((T).determinantComplexPower 1 s g : ℂ) * (χ (determinant g) : ℂ) := by
    funext g
    rw [equalRankExchangeMellinKernel_rankOne F π₁ π₂ hω₁ hω₂ s ℓ₁ ℓ₂ v₁ v₂ hℓ₁ hℓ₂,
      hχ]
  rw [he, equalRankExchangeAdditiveKernel_rankOne_character]

/-- The positive Fourier twist of the additive Mellin kernel is the actual
Tate Gauss integrand for the inverse character at `1 - s`. -/
theorem rankOneAdditiveMellinKernel_mul_character (χ : Quasicharacter F.Carrier)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (s : ℂ) (x : F.Carrier) :
    rankOneAdditiveMellinKernel F χ s x * ψ.complex x =
      gaussIntegrand T χ⁻¹ ψ.toAddChar (1 - s) x := by
  by_cases hx : x = 0
  · subst hx
    simp [rankOneAdditiveMellinKernel, zetaIntegrand, gaussIntegrand, characterExtension]
  · simp only [rankOneAdditiveMellinKernel, zetaIntegrand, ite_eq_right hx, one_mul,
      gaussIntegrand, characterExtension_inv, inv_inv, UnitaryAdditiveCharacter.complex_apply]
    rw [show -(1 - s) = s - 1 by ring]

end Langlands.Shahidi
