import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

/-! # Finite valuations of the rational entry of a virtual reference -/

open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- The rational entry in a number field inside the algebra is integral above
`p`. Its multiplier has the valuation of `p^r` at the same places. -/
def VirtualReferenceValuationsStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes) (M : Type) [Field M] [NumberField M]
    (ι : M →ₐ[ℚ] A) (g : M) : Prop :=
  VirtualReferenceConditions (D := D) U γ →
  ι g = (D.rationalInvolution.underlyingUnit γ : A) →
  ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 →
    v.valuation M g ≤ 1 ∧
    v.valuation M (algebraMap ℚ M (D.rationalInvolution.multiplier γ : ℚ)) =
      v.valuation M (p : M) ^ r

end Langlands.Shimura.PEL.KottwitzPointCount
