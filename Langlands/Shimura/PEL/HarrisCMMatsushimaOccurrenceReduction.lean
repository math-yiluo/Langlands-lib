import Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement
import Langlands.Shimura.PEL.HarrisCMMatsushimaBettiComparison
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicInvariantComplements
import Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityOfHigherDirectImage

/-! # Middle-degree Matsushima occurrence from the natural comparison -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Matsushima injection gives the middle-degree occurrence from complex
uniformization and a transporter-natural λ-adic comparison. -/
theorem cmHarrisMatsushimaOccurrence_of_uniformization_and_naturality
    (hu : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hnat : ∀ {K : Type} [Field K] [NumberField K]
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
      CMHarrisLambdaBettiNaturalityStatement.{wS,wR} D C ρ preservation composition
        unitCoherence associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q existence geometry hRigid) :
    CMHarrisMatsushimaOccurrenceStatement.{wS,wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid := by
  classical
  intro hdiv hr K _ _ j V _ _ πf W _ _ _ ρ U hπ hfix hcoh
  obtain ⟨u⟩ := hu
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  refine cmHarrisMiddleDegreeOccurs_of_automorphicComparison D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid
    ρ (D.positiveRealScalarStabilizer C) (D.positiveRealScalarStabilizer_commute C)
    (D.positiveRealScalarStabilizer_ad C) πf j U u hdiv hπ hfix hcoh ?_ (hnat ρ) ?_
  · intro χ
    exact cmHarrisAutomorphicCharacterLevelHasInvariantComplements D C χ S
  · let : Algebra K ℂ := j.toAlgebra
    let : Nonempty u.index := u.nonempty_index
    intro hfixBetti χ
    exact exists_injective_cmHarrisAutomorphicBettiComparisonHom D C ρ χ
      (harrisMultiplier_pos_of_rank hr) hdiv u.index r U hfixBetti

/-- The middle-degree occurrence from a complex uniformization of the tower and the
vanishing of higher classical direct images in Artin's comparison. -/
theorem cmHarrisMatsushimaOccurrence_of_uniformization_and_higherDirectImage
    (hu : CMHarrisComplexUniformizationStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
    (hacyclic : Langlands.Cohomology.ArtinComparison.ArtinComparisonHigherDirectImageStatement) :
    CMHarrisMatsushimaOccurrenceStatement.{wS,wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid :=
  cmHarrisMatsushimaOccurrence_of_uniformization_and_naturality D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid hu
    fun ρ => cmHarrisLambdaBettiNaturality_of_higherDirectImage D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
      hacyclic

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
