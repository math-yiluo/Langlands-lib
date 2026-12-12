import Langlands.Shimura.PEL.HarrisKottwitzRegularLocalModels
import Langlands.Shimura.PEL.HarrisKottwitzRegularStableFibre
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparisonFromInputs

/-! # The regular count comparison on the Harris CM tower -/

open NumberField
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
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

/-- The regular point-count summands have finite support and their sum gives
the regular Lefschetz geometric side with the prescribed Haar measures. -/
theorem regularCountTestComparison :
    CMHarrisKottwitzRegularCountTestComparisonStatement D C ρ := by
  have : IsCMField K := IsCMField.ofCMExtension E K
  intro hD
  exact regularCountTestComparisonFromInputs D C ρ
    (fun _ _ hreg hconj => (relativeHasseMultiplicity_eq_of_geometricConjugacy D hD hreg hconj).symm)
    (fun _ _ _ _ _ _ _ T => regularFibreInnerFormModels_of_division D C T hD) hD

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
