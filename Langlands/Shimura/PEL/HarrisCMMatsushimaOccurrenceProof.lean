import Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceReduction
import Langlands.Shimura.PEL.HarrisComplexUniformizationProof
import Langlands.Cohomology.ArtinComparison.LocalSystemRows
import Langlands.Cohomology.ArtinComparison.LocalSystemRowsProof
import Langlands.Cohomology.ArtinComparison.ElementaryFibrationProof
import Langlands.AlgebraicGeometry.SmoothAffineNormalCrossingsCompactificationProof
import Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtensionProof
import Langlands.Cohomology.ArtinComparison.BoundedCoveringAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGAProof

/-! # Middle-degree Matsushima occurrence on the Harris CM tower -/

noncomputable section

universe wS wR

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry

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

open Langlands.Cohomology.ArtinComparison in
/-- Hecke-equivariant Matsushima occurrence in the middle degree of the Harris CM tower. -/
theorem cmHarrisMatsushimaOccurrence :
    CMHarrisMatsushimaOccurrenceStatement.{wS,wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid := by
  have hRE : AffineRiemannExistenceStatement :=
    affineRiemannExistence_of_normalCrossings smoothAffineNormalCrossingsCompactification
      (normalCrossingsComplementRiemannExistence_of_boundedFunctions
        normalCrossingsLocallyFreeBoundedFunctions
        (locallyFreeBoundedFunctionsAlgebraization_of_properGAGA properFiniteLocallyFreeGAGA))
  have hacyclic : ArtinComparisonHigherDirectImageStatement :=
    artinComparisonHigherDirectImage_of_effacement
      (artinEtaleLocalEffacement_of_constant
        (artinConstantLocalEffacement_of_elementaryFibrations
          artinElementaryFibrationNeighborhood
          (artinElementaryFibrationRows_of_localSystemRows hRE
            artinElementaryFibrationLocalSystemRows)
          (artinConstantLocalEffacementDegreeOne_of_affineRiemannExistence hRE)))
  exact cmHarrisMatsushimaOccurrence_of_uniformization_and_higherDirectImage D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    (cmHarrisComplexUniformization D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q)
    hacyclic

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
