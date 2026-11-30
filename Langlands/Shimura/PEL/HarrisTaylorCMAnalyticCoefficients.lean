import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticTower
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientSystem
import Langlands.Geometry.Analytic.SchemeAnalytificationSiteMorphism
import Langlands.Geometry.EtaleInverseImage
import Langlands.Sheaf.ModuleSheafUniverseLift
import Langlands.Sheaf.Equivariant.AnalyticEtaleCompactCohomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # The actual Harris coefficient systems on the local analytic CM levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

open Langlands.Shimura.Coefficients Opposite
open Langlands.Geometry.EtaleInverseImage (inverseImage)
open Langlands.Sheaf (moduleSheafUniverseLift)

variable (U : SmallCMLevel D) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "fieldOver" => cmFieldOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "fieldProjection" => cmFieldProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "fieldSeparated" => cmFieldSeparatedTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

private theorem moduleForgetPreservesFilteredColimits (R : Type) [CommRing R] :
    PreservesFilteredColimits (forget (ModuleCat.{1} R)) := by
  let S := ULift.{1, 0} R
  let e : S ≃+* R := ULift.ringEquiv
  let F : ModuleCat.{1} R ⥤ ModuleCat.{1} S := ModuleCat.restrictScalars e.toRingHom
  have : F.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  change PreservesFilteredColimits (F ⋙ forget (ModuleCat.{1} S))
  infer_instance

universe v w

/-- Module-valued sheafification on an essentially small site of universe one,
with the coefficient ring kept in universe zero. -/
theorem moduleSiteHasSheafify {I : Type 1} [Category.{v} I] [EssentiallySmall.{1} I]
    (J : GrothendieckTopology I) (R : Type) [CommRing R] : HasSheafify J (ModuleCat.{1} R) := by
  have : HasLimits (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have := moduleForgetPreservesFilteredColimits R
  exact hasSheafifyEssentiallySmallSite J (ModuleCat.{1} R)

/-- The costructured arrow diagrams have colimits of the required size in the
same coefficient module category. -/
theorem moduleHasLeftKanExtensions {I J : Type 1} [Category.{v} I] [Category.{w} J]
    [UnivLE.{w, 1}]
    (F : I ⥤ J) (R : Type) [CommRing R] :
    ∀ P : I ⥤ ModuleCat.{1} R, F.HasLeftKanExtension P := by
  intro P
  have : F.HasPointwiseLeftKanExtension P := fun j => by
    change HasColimit (CostructuredArrow.proj F j ⋙ P)
    infer_instance
  infer_instance

/-- Pull a small étale module sheaf back along a scheme map to a separated scheme
of locally finite type over the analytic field, lift the module universe, and analytify. -/
def analyticCoefficientPullback (k : Type) [NontriviallyNormedField k]
    [IsUltrametricDist k] [CompleteSpace k]
    (X : (separatedLocallyFiniteTypeOver k).FullSubcategory) {S : Scheme.{0}}
    (p : X.obj.left ⟶ S) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})
    (R : Type) [CommRing R] :
    Sheaf S.smallEtaleTopology (ModuleCat.{0} R) ⥤
      Sheaf (etaleTopology ((localizedAnalytification k).obj X)) (ModuleCat.{1} R) := by
  let : HasSheafify (etaleTopology ((localizedAnalytification k).obj X)) (ModuleCat.{1} R) :=
    have := Langlands.Sheaf.Equivariant.Analytic.etaleSite_essentiallySmall_points.{0, 0, 0}
      ((localizedAnalytification k).obj X)
    moduleSiteHasSheafify _ R
  let := moduleHasLeftKanExtensions (separatedEtaleAnalytification k X hSmall).op R
  exact inverseImage p R ⋙ moduleSheafUniverseLift _ R ⋙
    analyticEtaleSheaf k X hSmall (ModuleCat.{1} R)

/-- Send an algebraic étale module sheaf on the original represented CM level to
its inverse image on the corresponding local analytic level. The field base change
is along the actual projection of the scheme pullback. -/
def cmFieldAnalyticCoefficientPullback (R : Type) [CommRing R] :
    Sheaf (Scheme.smallEtaleTopology ((original).obj U)) (ModuleCat.{0} R) ⥤
      Sheaf (etaleTopology ((anTower).obj U)) (ModuleCat.{1} R) :=
  analyticCoefficientPullback kLocal ((fieldSeparated).obj U) ((fieldProjection).app U) hSmall R

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "coefficientRing" => HarrisCoefficientIntegers K p
local notation "coefficients" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "analyticPullback" => cmFieldAnalyticCoefficientPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U hSmall coefficientRing

/-- The original full Harris coefficient system and its reduction maps on the
actual local analytic CM level. -/
def cmFieldHarrisAnalyticCoefficientSystem : ℕᵒᵖ ⥤
    Sheaf (etaleTopology ((anTower).obj U)) (ModuleCat.{1} coefficientRing) :=
  (coefficients) ⋙ analyticPullback

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
