import Langlands.Shimura.PEL.HarrisKottwitzAdelicFibreComparison
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerTorus
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricRegrouping
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealEllipticity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzExtensionHaar
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparisonReduction
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerSignProof

/-! # The regular count comparison from global and local inputs -/

noncomputable section

open NumberField MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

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

local notation "σ" => D.rationalInvolution

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

/-- Stable Hasse multiplicity constancy and local inner-form models imply
the regular count comparison at the conjugated reflex embedding. -/
abbrev CMHarrisKottwitzRegularCountTestComparisonFromInputsStatement : Prop :=
  (∀ γ ζ, IsRegularRational D γ → (σ).IsGeometricallyConjugate γ ζ →
    relativeHasseMultiplicity D ζ = relativeHasseMultiplicity D γ) →
  (∀ (p : ℕ) [Fact p.Prime], IsUnramifiedAt (rationalPrimePlace p) K →
    ∀ (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
      (θ : ℂ →+* PadicAlgCl p) (j : ℕ), 0 < j →
    ∀ T : TestDatum.{0, 0, 0, 0} c (countReflexEmbedding θ) C.hodgeFunction
      (countReflexExponent θ C.distinguishedEmbedding C.hodgeFunction j),
    ∀ γ, IsRegularRational D γ →
      RegularFibreInnerFormModels T ((σ).diagonalPoints (BaseField p) γ)) →
  CMHarrisKottwitzRegularCountTestComparisonStatement D C ρ

omit [Module.Finite Kcoeff Vcoeff] in
theorem regularCountTestComparisonFromInputs :
    CMHarrisKottwitzRegularCountTestComparisonFromInputsStatement D C ρ := by
  intro hmul hmodels
  have hgeometric : HarrisKottwitzRegularGeometricSideStatement D := by
    apply harrisKottwitzRegularGeometricSide_of_card D
    intro _ γ η hγ hη
    have htorus := IsTorus.isRelativeTorus (regularRationalCentralizerTorus D C γ hγ)
    rw [card_rationalClassesAtRealAndFinite_of_connectedCentralizer D γ htorus.geometricallyConnected,
      hmul γ η hγ hη]
  refine regularCountTestComparisonReduction D C ρ
    hgeometric commutativeCentralizerSign (regularRealEllipticity D C) hmul ?_
  intro p hp hunr c θ j hj T
  refine ⟨hmodels p hunr c θ j hj T, ?_⟩
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro μext _ _
  exact extensionHaarRightInvariant C T μext

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
