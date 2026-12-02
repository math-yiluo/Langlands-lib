import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticIntermediateCover
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCompactRestriction
import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisSubgroupCompactTrace

/-! # Derived compact trace for CM level inclusions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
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
open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]
  (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)

open Langlands.Analytic Langlands.Sheaf.Equivariant.Analytic
open Langlands.Geometry.EtalePullback (restriction)
open Langlands.Shimura.Coefficients

local notation "ιVU" => smallCMInclusion D hVU
local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "anTower" => cmFieldAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "space" T:max => (anTower).obj T
local notation "refinement" => smallCMNormalRefinement D U V
local notation "leV" => smallCMNormalRefinement_le_fine D U V
local notation "fullGroup" => SmallCMResidualGroup D U refinement
local notation "deckSubgroup" => smallCMResidualSubgroup D U V refinement hVU
local notation "rigid" => cmSmallLevelRigidity D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "fullCover" => cmFieldAnalyticNormalGaloisCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U refinement ((leV).trans hVU)
  ((rigid) U.obj U.property)
local notation "midCover" => cmFieldAnalyticIntermediateGaloisCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U V refinement hVU leV
local notation "composeCover" => cmFieldAnalyticIntermediateGaloisCover_comp D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U V refinement hVU leV
local notation "deckMatch" => cmFieldAnalyticIntermediateGaloisCover_deck D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U V refinement hVU leV
local notation "hSmall" => strongEtaleSmallIndexComparison.{0}
local notation "hEtale" => cmFieldAnalyticTower_map_etale D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal ιVU

universe w

variable (R : Type) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))]

local notation "liftedRing" => ULift.{1, 0} R
local notation "coefficientSystem" T:max =>
  ℕᵒᵖ ⥤ Sheaf ((original).obj T).smallEtaleTopology (ModuleCat.{0} R)
local notation "schemeRes" => restriction ((original).map ιVU) (ModuleCat.{0} R)
local notation "anCoefficients" T:max => cmFieldAnalyticCoefficientPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal T hSmall R ⋙
  etaleCoefficientULift (space T) R
local notation "pointField" T:max => chooseCommonPointField.{0, 0, 0} (space T)
local notation "pointAxioms" T:max =>
  EtaleSite.geometricPointStatement kLocal (pointField T).carrier (space T)
local notation "compactOn" T:max =>
  etaleCompactComplex.{0, 0, 1, _} (pointField T).carrier (pointAxioms T) liftedRing
local notation "compactComplex" T:max => cmFieldAnalyticCompactComplexOf D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal T hSmall R
local notation "levelHausdorff" => cmFieldAnalyticLevel_t2Space D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "compactRestriction" => cmFieldAnalyticCompactComplexRestriction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal ιVU hSmall R

local notation "analyticRes" => etaleRestriction.{0, 0, 1} hEtale liftedRing
local notation "hk" => cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor relativeDualSchemeExistence relativeDualSchemeGeometry
  (fun T : SmallCMLevel D => (rigid) T.obj T.property)
  DominantUnramifiedEtaleProof.dominantUnramifiedEtale q ιVU
local notation "hf" => cmSchemeTower_map_isFinite_of_dominantCriterion D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor relativeDualSchemeExistence relativeDualSchemeGeometry
  (fun T : SmallCMLevel D => (rigid) T.obj T.property)
  DominantUnramifiedEtaleProof.dominantUnramifiedEtale q ιVU

private def analyticCoefficientIso (M : coefficientSystem U) (N : coefficientSystem V)
    (e : letI : Etale ((original).map ιVU) := hk; M ⋙ schemeRes ≅ N) :
    (M ⋙ anCoefficients U) ⋙ analyticRes ≅ N ⋙ anCoefficients V := by
  letI : Etale ((original).map ιVU) := hk
  exact Functor.isoWhiskerLeft M (cmFieldAnalyticLiftedCoefficientRestrictionIso D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q kLocal ιVU
    hSmall R hk) ≪≫ Functor.isoWhiskerRight e (anCoefficients V)

local notation "analyticIso" => analyticCoefficientIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U V hVU R

set_option maxHeartbeats 3600000 in
/-- Compact trace along the actual CM inclusion, using its common normal refinement.
The fine system is identified with restriction of the coarse system. -/
def cmFieldAnalyticInclusionCompactComplexTrace (M : coefficientSystem U) (N : coefficientSystem V)
    (e : letI : Etale ((original).map ιVU) := hk; M ⋙ schemeRes ≅ N) :
    (compactComplex V) N ⟶ (compactComplex U) M := by
  letI : ((refinement).obj.subgroup.subgroupOf V.obj.subgroup).Normal :=
    smallCMNormalRefinement_normal_fine D U V hVU
  letI : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  letI : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  letI : Finite (fullGroup) := smallCMResidualGroup_finite D U refinement
  letI : Fintype ((fullGroup) ⧸ (deckSubgroup)) := Fintype.ofFinite _
  exact Functor.whiskerRight (analyticIso M N e).inv (compactOn V) ≫
    Functor.whiskerLeft (M ⋙ anCoefficients U)
      (etaleSubgroupCompactComplexTrace.{0, 0, 1, 0, w} fullCover deckSubgroup midCover
        hEtale composeCover deckMatch liftedRing
        (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U)
        (cmChosenPointProjection_surjective (space V)) (cmChosenPointProjection_surjective (space U)))

local notation "inclusionTrace" => cmFieldAnalyticInclusionCompactComplexTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU R

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 2200 in
/-- Proper pullback followed by the compact trace multiplies by the original level index. -/
theorem cmFieldAnalyticInclusionCompactComplexRestriction_trace
    (M : coefficientSystem U) (N : coefficientSystem V)
    (e : letI : Etale ((original).map ιVU) := hk; M ⋙ schemeRes ≅ N) :
    compactRestriction hk hf M N e.hom ≫ inclusionTrace M N e =
      Nat.card (SmallCMResidualGroup D U V) • 𝟙 _ := by
  let : ((refinement).obj.subgroup.subgroupOf V.obj.subgroup).Normal :=
    smallCMNormalRefinement_normal_fine D U V hVU
  let : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  let : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  let : Finite (fullGroup) := smallCMResidualGroup_finite D U refinement
  let : Fintype ((fullGroup) ⧸ (deckSubgroup)) := Fintype.ofFinite _
  let hV := cmChosenPointProjection_surjective (space V)
  let hU := cmChosenPointProjection_surjective (space U)
  let hProper := isProperMap_of_finiteGaloisFactorization fullCover deckSubgroup midCover composeCover
  let pull := etaleCompactComplexRestriction.{0, 0, 1, w} hEtale liftedRing
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U) hV hU hProper
  let trace := etaleSubgroupCompactComplexTrace.{0, 0, 1, 0, w} fullCover deckSubgroup midCover
    hEtale composeCover deckMatch liftedRing
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U) hV hU
  have hDegree : pull ≫ trace = Fintype.card ((fullGroup) ⧸ (deckSubgroup)) • 𝟙 _ :=
    etaleSubgroupCompactComplexRestriction_trace.{0, 0, 1, 0, w} fullCover deckSubgroup midCover
      hEtale composeCover deckMatch liftedRing
      (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U) hV hU hProper
  have hIndex : Fintype.card ((fullGroup) ⧸ (deckSubgroup)) = Nat.card (SmallCMResidualGroup D U V) := by
    rw [← Nat.card_eq_fintype_card]
    exact smallCMResidualSubgroup_index D U V refinement hVU leV
  apply NatTrans.ext
  funext i
  let Q := (anCoefficients U).obj (M.obj i)
  let A := (analyticIso M N e).app i
  let I := (compactOn V).mapIso A
  change (pull.app Q ≫ I.hom) ≫ I.inv ≫ trace.app Q = Nat.card (SmallCMResidualGroup D U V) • 𝟙 _
  calc
    _ = pull.app Q ≫ trace.app Q := by
      rw [Category.assoc, I.hom_inv_id_assoc]
    _ = _ := by
      simpa only [hIndex, NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app] using
        congrArg (fun a => NatTrans.app a Q) hDegree


variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)

local notation "harrisRing" => HarrisCoefficientIntegers K p
local notation "harrisCoefficients" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  relativeDualSchemeExistence relativeDualSchemeGeometry ((rigid) U.obj U.property)
local notation "pulledHarrisCoefficients" =>
  harrisCoefficients ⋙ restriction ((original).map ιVU) (ModuleCat.{0} harrisRing)

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

local notation "coarseHarrisComplex" => cmFieldHarrisAnalyticCompactComplex D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm
  relativeDualSchemeExistence relativeDualSchemeGeometry ((rigid) U.obj U.property)
local notation "fineHarrisComplex" => cmFieldAnalyticCompactComplexOf D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal V hSmall harrisRing
  pulledHarrisCoefficients

set_option maxHeartbeats 4000000 in
/-- Derived inclusion trace for the full Harris system at the coarse level and its actual
restriction to the fine level. -/
def cmFieldHarrisAnalyticInclusionCompactComplexTrace :
    letI : Etale ((original).map ιVU) := hk
    fineHarrisComplex ⟶ coarseHarrisComplex :=
  letI : Etale ((original).map ιVU) := hk
  cmFieldAnalyticInclusionCompactComplexTrace D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal U V hVU harrisRing
    harrisCoefficients pulledHarrisCoefficients (Iso.refl _)

set_option maxHeartbeats 4000000 in
/-- Pullback and trace for the full Harris system compose to the original level index. -/
theorem cmFieldHarrisAnalyticInclusionCompactComplexRestriction_trace :
    letI : Etale ((original).map ιVU) := hk
    cmFieldAnalyticCompactComplexRestriction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal ιVU hSmall harrisRing hk hf
      harrisCoefficients pulledHarrisCoefficients (𝟙 _) ≫
        cmFieldHarrisAnalyticInclusionCompactComplexTrace D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU
          ρ p m hm =
      Nat.card (SmallCMResidualGroup D U V) • 𝟙 coarseHarrisComplex :=
  let : Etale ((original).map ιVU) := hk
  cmFieldAnalyticInclusionCompactComplexRestriction_trace D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU
    harrisRing harrisCoefficients pulledHarrisCoefficients (Iso.refl _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
