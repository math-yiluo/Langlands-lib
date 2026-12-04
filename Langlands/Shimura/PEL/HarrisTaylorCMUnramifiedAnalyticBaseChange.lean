import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedAnalyticTower
import Langlands.Geometry.Analytic.SchemeAnalytificationScalarExtensionNaturality

/-! # Analytic scalar extension of the represented CM unramified tower -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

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

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)
open Langlands.Global.FiniteCompletion
  (CompletedUnramified unramifiedBaseNormedField unramifiedBase_ultrametric
    unramifiedBase_complete completedUnramifiedNormedAlgebra)

variable (v : Global.FinitePlace F)

local notation "Kloc" => Global.FiniteCompletion F v
local notation "Knr" => CompletedUnramified v

local notation "separatedTower" K => cmFieldSeparatedTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K

private abbrev baseSeparatedTower :=
  letI := unramifiedBaseNormedField v
  separatedTower Kloc

/-- The successive base-change comparison between the represented schemes,
 lifted to the separated locally finite type categories used in analytification. -/
def cmUnramifiedSeparatedTowerBaseChangeIso : (separatedTower Knr) ≅
    (baseSeparatedTower D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor q v) ⋙
      (@separatedOverBaseChange Kloc Knr (unramifiedBaseNormedField v) inferInstance inferInstance) := by
  letI := unramifiedBaseNormedField v
  let P := separatedLocallyFiniteTypeOver Knr
  let source := separatedTower Knr
  let target := (baseSeparatedTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q v) ⋙
      separatedOverBaseChange Kloc Knr
  refine (P.fullyFaithfulι.whiskeringRight (SmallCMLevel D)).preimageIso
    (X := source) (Y := target) ?_
  exact cmUnramifiedOverTowerBaseChangeIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v

/-- Scalar extension of the represented analytic tower over the finite-place
 completion agrees naturally with analytification of the actual unramified
 CM scheme tower. The comparison includes all level and Hecke transporters. -/
def cmUnramifiedAnalyticBaseChangeIso :
    cmUnramifiedScalarExtendedAnalyticTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v ≅
      cmUnramifiedAnalyticTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v := by
  letI := unramifiedBaseNormedField v
  letI := unramifiedBase_ultrametric v
  letI := unramifiedBase_complete v
  let T := baseSeparatedTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q v
  let A := localizedAnalytification Kloc
  let B := localizedAnalytification Knr
  let E := @localizedFunctor.{0, 0, 0, 0} Kloc (unramifiedBaseNormedField v).toNormedField
    (unramifiedBase_ultrametric v) (unramifiedBase_complete v) Knr _ _ _
    (completedUnramifiedNormedAlgebra v)
  let P := separatedOverBaseChange Kloc Knr
  let e := cmUnramifiedSeparatedTowerBaseChangeIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v
  let compare := @Localized.scalarExtensionAnalytificationIso Kloc Knr (unramifiedBaseNormedField v)
    (unramifiedBase_ultrametric v) (unramifiedBase_complete v) _ _ _ (completedUnramifiedNormedAlgebra v)
  exact Functor.associator T A E ≪≫ Functor.isoWhiskerLeft T compare ≪≫
    (Functor.associator T P B).symm ≪≫ Functor.isoWhiskerRight e.symm B

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
