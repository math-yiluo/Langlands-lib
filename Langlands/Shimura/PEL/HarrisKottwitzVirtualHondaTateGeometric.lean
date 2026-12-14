import Langlands.AbelianVariety.FiniteField.HondaTateExistenceStatement
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePower

/-! # Geometric occurrence of a regular similitude at the original period -/

open Langlands.AbelianScheme Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- Realize the rational minimal polynomial geometrically at the given period,
assuming ordinary Honda–Tate existence over finite fields. -/
def VirtualGeometricOccurrenceStatement
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (v : FinitePlacesAbove K (rationalPrimePlace p)) (γ : D.rationalInvolution.similitudes) : Prop :=
  letI := D.finite
  letI := D.similitudeSubfieldField γ hD
  letI := D.similitudeSubfieldBaseAlgebra γ
  letI : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  let M := ↥(D.similitudeSubfield γ)
  let g : M := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
  AbelianVariety.HondaTateExistenceStatement → VirtualReferenceConditions (D := D) U γ →
  ∃ X : VirtualTwist v r, Nontrivial (End0 X.abelian) ∧ minpoly ℚ X.frobenius = minpoly ℚ g

end Langlands.Shimura.PEL.KottwitzPointCount
