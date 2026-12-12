import Langlands.Shimura.PEL.HarrisKottwitzRegularLocalModels
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparisonFromInputs

/-! # The regular count comparison from stable Hasse multiplicity -/

noncomputable section

open NumberField
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- Stable constancy of relative Hasse multiplicity for a division algebra
implies the regular count comparison at the conjugated reflex embedding. -/
def CMHarrisKottwitzRegularCountTestComparisonFromHasseMultiplicityStatement
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
    [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap F₀ K) τ₀))
    {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
    {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
    (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff) : Prop :=
  (D.IsDivision → ∀ gamma zeta,
    IsRegularRational D gamma → D.rationalInvolution.IsGeometricallyConjugate gamma zeta →
      relativeHasseMultiplicity D zeta = relativeHasseMultiplicity D gamma) →
  CMHarrisKottwitzRegularCountTestComparisonStatement D C ρ

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀))
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)

/-- Construct the local models using the division hypothesis of the count comparison. -/
theorem regularCountTestComparisonFromHasseMultiplicity :
    CMHarrisKottwitzRegularCountTestComparisonFromHasseMultiplicityStatement D C ρ := by
  intro hmul hD
  exact regularCountTestComparisonFromInputs D C ρ (hmul hD)
    (fun _ _ _ _ _ _ _ T => regularFibreInnerFormModels_of_division D C T hD) hD

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
