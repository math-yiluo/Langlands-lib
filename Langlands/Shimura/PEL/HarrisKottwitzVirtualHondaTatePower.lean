import Langlands.AbelianVariety.FiniteField.HondaTateStatement
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # A Weil power for a regular virtual reference -/

open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- Isolate the integral Weil factor of a positive power, with a common
prime-to-`p` denominator for the residual unit and its inverse. -/
def VirtualReferencePowerStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes) : Prop :=
  letI := D.finite
  letI := D.similitudeSubfieldField γ hD
  letI := D.similitudeSubfieldBaseAlgebra γ
  letI : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  let M := ↥(D.similitudeSubfield γ)
  let g : M := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
  VirtualReferenceConditions (D := D) U γ →
  ∃ (s : ℕ) (π t : Mˣ), 0 < s ∧ g ^ s = (π : M) * (t : M) ∧
    (π : M) * D.similitudeSubfieldInvolution γ hD π = (p : M) ^ (r * s) ∧
    IsIntegral ℤ (π : M) ∧
    (∀ τ : M →+* ℂ, Langlands.AbelianVariety.IsWeilQNumber (p ^ (r * s)) (τ π)) ∧
    (∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 → v.valuation M (t : M) = 1) ∧
    ∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : M) * (t : M)) ∧
      IsIntegral ℤ ((d : M) * (↑(t⁻¹) : M))

end Langlands.Shimura.PEL.KottwitzPointCount
