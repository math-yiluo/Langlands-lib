import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSimple
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSimilitudeActionProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateNormProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePadicProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateMultiplicityProof

/-! # A virtual twist with self-centralizing field action -/

open AlgebraicGeometry
set_option maxHeartbeats 2600000
open Langlands.AbelianScheme Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

theorem virtualSimpleAction
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hD : D.IsDivision) {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (v : FinitePlacesAbove K (rationalPrimePlace p)) (γ : D.rationalInvolution.similitudes) :
    VirtualSimpleActionStatement D C hD U v γ := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  intro h
  let M := ↥(D.similitudeSubfield γ)
  let g : M := ⟨(D.rationalInvolution.underlyingUnit γ : A), Algebra.self_mem_adjoin_singleton _ _⟩
  have : IsTotallyComplex M := isTotallyComplex_of_algebra K M
  have : IsSimpleRing A := D.simple
  have hg : g ≠ 0 := by
    intro h0
    exact (D.rationalInvolution.underlyingUnit γ).ne_zero (congrArg Subtype.val h0)
  obtain ⟨X, ρ, hρ, he⟩ := virtualSimilitudeAction D C hD U v γ h
  obtain ⟨δ, _, hn⟩ := h.2.2.2.2
  have norm := virtualRegularFieldNorm D U (KottwitzTriple.mk (D := D) (p := p) γ 1 δ)
    hD h.2.2.1 hn
  have norm' : ∀ [a : Algebra ℚ M], ∃ b : U.field.Carrier ⊗[ℚ] M,
      ((List.range r).map fun i => AlgebraInvolution.changeCoefficients
        ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g := by
    intro a
    have eq : a = (D.similitudeSubfield γ).algebra' := Subsingleton.elim _ _
    subst a
    exact norm
  have : ConnectedSpace X.abelian.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton X.abelian.X.hom
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ X.abelian.X.hom inferInstance inferInstance
  obtain ⟨V, _, _, _, dim, act⟩ := virtualPadicCommutant U X ρ g d he hd hg norm'
  exact virtualMultiplicityOne X ρ g d V hρ he hd dim act

end Langlands.Shimura.PEL.KottwitzPointCount
