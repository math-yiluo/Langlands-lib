import Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityStatement
import Langlands.Shimura.PEL.HarrisTaylorCMStageSectionTransport
import Langlands.Shimura.PEL.HarrisTaylorCMCompletedScaledBettiComparison
import Langlands.Shimura.PEL.HarrisTaylorCMArtinTorsionComparison
import Langlands.Cohomology.ArtinComparison.DegreeZeroComparison
import Langlands.Cohomology.ArtinComparison.Effacement

/-! # The natural λ-adic and Betti comparison from Artin's higher direct image vanishing -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" => ∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K ℓ))

set_option hygiene false in
local notation "lambdaCohomology(" ℓ "," lam "," i ")" =>
  cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i

set_option maxHeartbeats 1500000 in
/-- Given the vanishing of the higher classical direct images of analytified finite locally
constant étale sheaves on smooth quasi-compact complex schemes, the isomorphism, natural on
all small-level transporters, between the λ-adic level cohomology with its Galois action
forgotten and `K_λ ⊗_K` the Betti cohomology of the product of copies of the complex
quotient indexed by the uniformization. -/
def cmHarrisLambdaBettiNaturalIsoOfHigherDirectImage
    (hacyclic : ArtinComparison.ArtinComparisonHigherDirectImageStatement)
    (u : uniformization) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ) :
    lambdaCohomology(ℓ, lam, i) ⋙
        Action.forget (ModuleCat.{0} (FiniteCompletion K lam.1)) (Field.absoluteGaloisGroup F) ≅
      cmHarrisBettiComponentLevelCohomology D C ρ u.index i ⋙
        ModuleCat.extendScalars (algebraMap K (FiniteCompletion K lam.1)) := by
  let := fun U : SmallCMLevel D => HasDerivedCategory.standard
    (EtaleDerivedSections.ModuleSheaf ((cmHarrisComplexOverTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U).left
      (HarrisCoefficientIntegers K ℓ))
  have hstage : CMHarrisStageSectionTransportStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ u existence geometry
      hRigid := by
    intro Z Z' a O k s j
    exact cmHarrisStageSectionTransport D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ ρ u existence geometry hRigid a O k s j
  have hCompat : CMHarrisIntegralCoefficientScalarTransportStatement D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ u existence geometry
      hRigid lam := by
    intro Z Z' a
    exact cmHarrisIntegralCoefficientScalarTransport_of_stageSections D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ u existence geometry
      hRigid lam hstage a
  exact cmHarrisLambdaBettiComparisonIso_of_coefficientScalarTransport D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ u existence geometry
    hRigid lam (fun U => ArtinComparison.artinComparisonUnit _ _)
    (fun U => hacyclic _ _) hCompat i

/-- Vanishing of the higher classical direct images of analytified finite locally constant
étale sheaves on smooth quasi-compact complex schemes gives the transporter-natural
λ-adic and Betti comparison on the Harris CM tower, for every complex uniformization. -/
theorem cmHarrisLambdaBettiNaturality_of_higherDirectImage
    (hacyclic : ArtinComparison.ArtinComparisonHigherDirectImageStatement) :
    CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid := by
  intro u _hdiv ℓ _ _ lam i
  exact ⟨cmHarrisLambdaBettiNaturalIsoOfHigherDirectImage D C ρ preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hacyclic u ℓ lam i⟩

/-- The same comparison from Artin's étale-local effacement of positive classical cohomology. -/
theorem cmHarrisLambdaBettiNaturality_of_effacement
    (heff : ArtinComparison.ArtinEtaleLocalEffacementStatement) :
    CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid :=
  cmHarrisLambdaBettiNaturality_of_higherDirectImage D C ρ preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid
    (ArtinComparison.artinComparisonHigherDirectImage_of_effacement heff)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
