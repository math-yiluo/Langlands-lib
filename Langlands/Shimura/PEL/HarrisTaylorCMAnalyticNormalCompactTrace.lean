import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalCover
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCompactRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMNormalFiniteness
import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisDerivedCompactTrace

/-! # Derived compact trace for normal forgetting in the CM tower -/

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
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

open Langlands.Analytic Langlands.Sheaf.Equivariant.Analytic
open Langlands.Geometry.EtalePullback (restriction)
open Langlands.Shimura.Coefficients

local notation "Γ" => SmallCMResidualGroup D U V
local notation "ιVU" => smallCMInclusion D hVU
local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "anTower" => cmFieldAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "space" T:max => (anTower).obj T
local notation "normalCover" => cmFieldAnalyticNormalGaloisCover D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U V hVU

variable (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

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

variable (hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor U.obj)

local notation "cover" => normalCover hRigid
local notation "analyticRes" => etaleRestriction.{0, 0, 1} (cover).etale_map liftedRing

omit [IsUltrametricDist kLocal] [CompleteSpace kLocal] [Algebra F kLocal] in
include hRigid in
private theorem normalMapEtale : Etale ((original).map ιVU) :=
  cmNormalProjection_etale_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U V hVU q relativeDualSchemeExistence
    relativeDualSchemeGeometry hRigid DominantUnramifiedEtaleProof.dominantUnramifiedEtale

local notation "hk" => normalMapEtale D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U V hVU hRigid

omit [IsUltrametricDist kLocal] [CompleteSpace kLocal] [Algebra F kLocal] in
private theorem normalMapFinite : IsFinite ((original).map ιVU) :=
  cmNormalProjection_isFinite_of_dualGeometry D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U V hVU q relativeDualSchemeExistence
    relativeDualSchemeGeometry

local notation "hf" => normalMapFinite D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U V hVU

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
  polarizationStability compatibility h htor q kLocal U V hVU hSmall R hRigid

set_option maxHeartbeats 3600000 in
/-- The finite residual-quotient trace on the full compact complex diagram. The
coefficients on the fine level are identified with restriction of the coarse system. -/
def cmFieldAnalyticNormalCompactComplexTrace (M : coefficientSystem U) (N : coefficientSystem V)
    (e : letI : Etale ((original).map ιVU) := hk; M ⋙ schemeRes ≅ N) :
    (compactComplex V) N ⟶ (compactComplex U) M := by
  letI : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  letI : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  letI : Finite (Γ) := smallCMResidualGroup_finite D U V
  letI : Fintype (Γ) := Fintype.ofFinite _
  exact Functor.whiskerRight (analyticIso M N e).inv (compactOn V) ≫
    Functor.whiskerLeft (M ⋙ anCoefficients U)
      (etaleGaloisCompactComplexTrace.{0, 0, 1, 0, w} cover liftedRing
        (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U)
        (cmChosenPointProjection_surjective (space V)) (cmChosenPointProjection_surjective (space U)))

local notation "normalTrace" => cmFieldAnalyticNormalCompactComplexTrace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU hSmall R hRigid

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 2200 in
/-- Proper pullback along normal forgetting followed by trace acts by the order
of the residual group on every stage of the coarse complex diagram. -/
theorem cmFieldAnalyticNormalCompactComplexRestriction_trace
    (M : coefficientSystem U) (N : coefficientSystem V)
    (e : letI : Etale ((original).map ιVU) := hk; M ⋙ schemeRes ≅ N) :
    compactRestriction hk hf M N e.hom ≫ normalTrace M N e = Nat.card (Γ) • 𝟙 _ := by
  let : T2Space (localizedSpaceFunctor.obj (space V)) := levelHausdorff V
  let : T2Space (localizedSpaceFunctor.obj (space U)) := levelHausdorff U
  let : Finite (Γ) := smallCMResidualGroup_finite D U V
  let : Fintype (Γ) := Fintype.ofFinite _
  let hV := cmChosenPointProjection_surjective (space V)
  let hU := cmChosenPointProjection_surjective (space U)
  let pull := etaleCompactComplexRestriction.{0, 0, 1, w} (cover).etale_map liftedRing
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U)
    hV hU (cover).isProperMap
  let trace := etaleGaloisCompactComplexTrace.{0, 0, 1, 0, w} cover liftedRing
    (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U) hV hU
  have hDegree : pull ≫ trace = Fintype.card (Γ) • 𝟙 _ :=
    etaleGaloisCompactComplexRestriction_trace.{0, 0, 1, 0, w} cover liftedRing
      (pointField V).carrier (pointField U).carrier (pointAxioms V) (pointAxioms U) hV hU
  apply NatTrans.ext
  funext i
  let Q := (anCoefficients U).obj (M.obj i)
  let A := (analyticIso M N e).app i
  let I := (compactOn V).mapIso A
  change (pull.app Q ≫ I.hom) ≫ I.inv ≫ trace.app Q = Nat.card (Γ) • 𝟙 _
  calc
    _ = pull.app Q ≫ trace.app Q := by
      rw [Category.assoc, I.hom_inv_id_assoc]
    _ = _ := by
      simpa only [Nat.card_eq_fintype_card, NatTrans.comp_app, NatTrans.app_nsmul,
        NatTrans.id_app] using congrArg (fun a => NatTrans.app a Q) hDegree

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

local notation "harrisRing" => HarrisCoefficientIntegers K p
local notation "harrisCoefficients" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "pulledHarrisCoefficients" =>
  harrisCoefficients ⋙ restriction ((original).map ιVU) (ModuleCat.{0} harrisRing)

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

local notation "coarseHarrisComplex" => cmFieldHarrisAnalyticCompactComplex D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm
  existence geometry hRigid
local notation "fineHarrisComplex" => cmFieldAnalyticCompactComplexOf D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal V hSmall harrisRing
  pulledHarrisCoefficients

set_option maxHeartbeats 3600000 in
/-- Derived trace for the full Harris system at the coarse level and its actual
restriction to the fine level. -/
def cmFieldHarrisAnalyticNormalCompactComplexTrace :
    letI : Etale ((original).map ιVU) := hk
    fineHarrisComplex ⟶ coarseHarrisComplex :=
  letI : Etale ((original).map ιVU) := hk
  cmFieldAnalyticNormalCompactComplexTrace D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal U V hVU hSmall harrisRing hRigid
    harrisCoefficients pulledHarrisCoefficients (Iso.refl _)

set_option maxHeartbeats 3600000 in
/-- Pullback and trace for the full Harris system compose to the residual degree. -/
theorem cmFieldHarrisAnalyticNormalCompactComplexRestriction_trace :
    letI : Etale ((original).map ιVU) := hk
    cmFieldAnalyticCompactComplexRestriction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal ιVU hSmall harrisRing hk hf
      harrisCoefficients pulledHarrisCoefficients (𝟙 _) ≫
        cmFieldHarrisAnalyticNormalCompactComplexTrace D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU
          hSmall hRigid ρ p m hm existence geometry =
      Nat.card (Γ) • 𝟙 coarseHarrisComplex :=
  let : Etale ((original).map ιVU) := hk
  cmFieldAnalyticNormalCompactComplexRestriction_trace D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q kLocal U V hVU hSmall
    harrisRing hRigid harrisCoefficients pulledHarrisCoefficients (Iso.refl _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
