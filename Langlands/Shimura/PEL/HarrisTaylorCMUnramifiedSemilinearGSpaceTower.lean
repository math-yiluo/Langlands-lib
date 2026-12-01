import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSemilinearTower
import Langlands.Geometry.Analytic.CoefficientSemilinearGSpace

/-! # The scalar-extended CM tower as semilinear Galois spaces -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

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

open Langlands.Analytic (CompleteUltrametricField SpaceOverField)
open Langlands.Analytic.SpaceOverField
open Langlands.Global.FiniteCompletion

variable (v : Global.FinitePlace F)

local notation "K₀" => unramifiedBaseAnalyticField v
local notation "fieldInclusion" => unramifiedAnalyticFieldInclusion v
local notation "galois" => UnramifiedGaloisGroup v

local notation "baseTower" => cmUnramifiedBaseAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "compatibleBaseTower" => cmUnramifiedCompatibleBaseAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v
local notation "semilinearTower" => cmUnramifiedSemilinearAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- Every level of the local CM tower in the compatible localization has Hausdorff
underlying space. The saturation counit identifies it with the analytification of a
separated scheme. -/
theorem cmUnramifiedCompatibleBaseAnalyticTower_t2Space (U : SmallCMLevel D) :
    hausdorffCompatibleProperty.{0, 0} K₀ ((compatibleBaseTower).obj U) :=
  hausdorffCompatibleProperty_saturationInverse K₀ ((baseTower).obj U)
    (@cmFieldAnalyticLevel_t2Space E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q
      (Global.FiniteCompletion F v) (unramifiedBaseNormedField v) (unramifiedBase_ultrametric v)
      (unramifiedBase_complete v) _ U)

/-- The local CM tower in the compatible localization, as a tower of Hausdorff analytic
spaces over the finite-place completion. -/
def cmUnramifiedHausdorffBaseAnalyticTower :
    SmallCMLevel D ⥤ (hausdorffCompatibleProperty.{0, 0} K₀).FullSubcategory :=
  ObjectProperty.lift _ compatibleBaseTower
    (cmUnramifiedCompatibleBaseAnalyticTower_t2Space D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v)

variable (hc : CoefficientActionContinuityStatement.{0, 0, 0})

/-- Conditional on the coefficient continuity statement, the scalar-extended local CM tower
with the action of the unramified Galois group in its Krull topology, as a tower of
semilinear Galois spaces. Level and Hecke transporters are equivariant analytic maps. -/
def cmUnramifiedSemilinearGSpaceTower : SmallCMLevel D ⥤ SemilinearGSpace.{0, 0} galois :=
  cmUnramifiedHausdorffBaseAnalyticTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ⋙
    coefficientSemilinearGSpaceFunctor fieldInclusion hc galois (unramifiedIsometricGaloisAction v)
      (unramifiedIsometricGaloisAction_orbitContinuous v)

local notation "gspaceTower" => cmUnramifiedSemilinearGSpaceTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v hc

/-- Forgetting the continuity tests gives the semilinear action tower. -/
theorem cmUnramifiedSemilinearGSpaceTower_ι :
    gspaceTower ⋙ ObjectProperty.ι _ = semilinearTower :=
  rfl

/-- The equivariant étale site of a level of the tower, with the Krull topology on the
unramified Galois group. -/
abbrev CMUnramifiedSemilinearEtaleSite (U : SmallCMLevel D) :=
  SemilinearEquivariantEtaleSite ((gspaceTower).obj U)

/-- The topology generated by equivariant étale families that cover after forgetting
the action. -/
abbrev cmUnramifiedSemilinearEtaleTopology (U : SmallCMLevel D) :
    GrothendieckTopology (CMUnramifiedSemilinearEtaleSite D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v hc U) :=
  semilinearEquivariantEtaleTopology ((gspaceTower).obj U)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
