import Langlands.Representation.Archimedean.RelativeCohomologyCentralSplitting
import Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationProof
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction

/-! # The central-character decomposition of the Harris coefficients

The integral scalar weight decomposition in the Harris matrix chart gives an internal direct
sum of the character spaces for the positive real scalar points of the archimedean stabilizer.
See `HarrisCMCoefficientCharacterSplitting.md`.
-/

noncomputable section

open NumberField _root_.Algebra Langlands.Archimedean
open scoped Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution KottwitzReal

/-- The character of the positive real scalars with integral weight `m`. -/
def cmHarrisScalarPowerCharacter (m : ℤ) : positiveRealScalars →* ℂˣ :=
  (zpowGroupHom m).comp ((Units.map Complex.ofRealAm.toMonoidHom).comp
    positiveRealScalars.subtype)

theorem cmHarrisScalarPowerCharacter_coe (m : ℤ) (a : positiveRealScalars) :
    (cmHarrisScalarPowerCharacter m a : ℂ) = (a.1.val : ℂ) ^ m := by
  change (((Units.map Complex.ofRealAm.toMonoidHom a.1) ^ m : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "z" => D.positiveRealScalarStabilizer C

private theorem scalarPoint_chart (a : ℝˣ) :
    chart (scalarPoint D.rationalInvolution a) =
      harrisSplitCentralScalar n (E →+* ℝ) C.distinguished a := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (D.realMatrixEquiv C).commutes (a : ℝ)
  · rfl

/-- A weight space in the real chart is contained in the corresponding character space
of the stabilizer acting on the complexified coefficients. -/
theorem cmHarrisWeightSpace_le_coefficientCharacterVectors (m : ℤ) :
    harrisSplitCentralWeightSpace (cmHarrisRealCoefficientRep D C ρ) m ≤
      D.coefficientCharacterVectors C z (cmHarrisScalarPowerCharacter m) ρ := by
  intro v hv a
  change D.coefficientKRepresentation C ρ (z a) v =
    (cmHarrisScalarPowerCharacter m a : ℂ) • v
  rw [CentralSimpleUnitaryData.coefficientKRepresentation_apply]
  change D.coefficientRepresentation ρ (scalarPoint D.rationalInvolution a.1) v = _
  rw [← cmHarrisRealCoefficientRep_realSimilitudesEquiv D C ρ, scalarPoint_chart,
    cmHarrisScalarPowerCharacter_coe]
  exact hv a.1 a.2

/-- The inverse-character spaces of the positive real scalars give an internal
direct-sum decomposition of the complexified algebraic coefficients. -/
theorem cmHarrisCoefficientCharacterInternal [Module.Finite K W] :
    DirectSum.IsInternal (fun χ : positiveRealScalars →* ℂˣ =>
      D.coefficientCharacterVectors C z χ⁻¹ ρ) := by
  obtain ⟨_, _, hweights, _, _⟩ := cmHarrisCoefficientCentralWeights D C ρ
  have invInv (χ : positiveRealScalars →* ℂˣ) : χ⁻¹⁻¹ = χ := by
    apply MonoidHom.ext
    intro a
    change (χ a)⁻¹⁻¹ = χ a
    exact inv_inv _
  have hinv : Function.Injective (fun χ : positiveRealScalars →* ℂˣ => χ⁻¹) :=
    Function.Involutive.injective invInv
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (HarishChandraPair.iSupIndep_characterVectors
      ((D.coefficientKRepresentation C ρ).comp z)).comp hinv
  · apply top_unique
    rw [← hweights.submodule_iSup_eq_top]
    apply iSup_le
    intro m
    refine le_iSup_of_le (cmHarrisScalarPowerCharacter m)⁻¹ ?_
    rw [invInv]
    exact cmHarrisWeightSpace_le_coefficientCharacterVectors D C ρ m

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
