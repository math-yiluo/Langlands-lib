import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficients
import Langlands.Geometry.Analytic.CommonPointField.Choice
import Langlands.Geometry.Analytic.EtaleGeometricPointProof
import Langlands.Sheaf.Equivariant.AnalyticEtaleComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Compactly supported cohomology of the actual local analytic Harris coefficients -/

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
open Langlands.Sheaf.Equivariant.Analytic

variable (U : SmallCMLevel D) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

local notation "space" V => Functor.obj anTower V

/-- Regard analytic sheaf coefficients over a small ring as coefficients over its
isomorphic copy in the universe of the analytic étale site. -/
def etaleCoefficientULift {k : Type} [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    (X : LocalizedCategory.{0, 0, 0} (K := k))
    (R : Type) [CommRing R] :
    Sheaf (etaleTopology X) (ModuleCat.{1} R) ⥤
      Sheaf (etaleTopology X) (ModuleCat.{1} (ULift.{1, 0} R)) :=
  let e : ULift.{1, 0} R ≃+* R := ULift.ringEquiv
  let F' : ModuleCat.{1} R ⥤ ModuleCat.{1} (ULift.{1, 0} R) :=
    ModuleCat.restrictScalars e.toRingHom
  let : F'.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  sheafCompose (etaleTopology X) F'

universe w

section CompactComplex

variable (R : Type) [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))]

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} R

/-- Compactly supported analytic complexes of a full inverse system of algebraic sheaves
on a represented CM level after pullback and analytification. -/
def cmFieldAnalyticCompactComplexOf
    (M : ℕᵒᵖ ⥤ Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} R)) :
    ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} liftedRing) :=
  let P := chooseCommonPointField.{0, 0, 0} (space U)
  M ⋙ cmFieldAnalyticCoefficientPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal U hSmall R ⋙
    etaleCoefficientULift (space U) R ⋙
    etaleCompactComplex P.carrier (EtaleSite.geometricPointStatement kLocal P.carrier (space U))
      liftedRing

end CompactComplex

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

local notation "coefficients" => cmFieldHarrisAnalyticCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm existence geometry hRigid
local notation "coefficientRing" => HarrisCoefficientIntegers K p
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} coefficientRing

/-- The actual analytic coefficient system with scalars viewed in the larger
universe through the canonical ring isomorphism. -/
def cmFieldHarrisAnalyticLiftedCoefficientSystem : ℕᵒᵖ ⥤
    Sheaf (etaleTopology (space U)) (ModuleCat.{1} liftedRing) :=
  coefficients ⋙ etaleCoefficientULift (space U) coefficientRing

local notation "liftedCoefficients" => cmFieldHarrisAnalyticLiftedCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm existence geometry hRigid

/-- The full coefficient inverse diagram of ordinary compactly supported étale
cohomology on the actual local analytic CM level. -/
def cmFieldHarrisAnalyticCompactCohomology (d : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{1} liftedRing :=
  let P := chooseCommonPointField.{0, 0, 0} (space U)
  liftedCoefficients ⋙ etaleCompactCohomology P.carrier
    (EtaleSite.geometricPointStatement kLocal P.carrier (space U)) liftedRing d

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

/-- The corresponding inverse diagram in the bounded below derived category,
using the same geometric point field and all the original reduction maps. -/
def cmFieldHarrisAnalyticCompactComplex : ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} liftedRing) :=
  cmFieldAnalyticCompactComplexOf D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal U hSmall coefficientRing
    (cmHarrisCoefficientSystem D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q U ρ p m hm existence geometry hRigid)

/-- Each derived complex has the specified ordinary compactly supported cohomology. -/
def cmFieldHarrisAnalyticCompactComplexHomologyIso (i : ℕᵒᵖ) (d : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} liftedRing) d).obj
        ((cmFieldHarrisAnalyticCompactComplex D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm
          existence geometry hRigid).obj i) ≅
      (cmFieldHarrisAnalyticCompactCohomology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm
        existence geometry hRigid d).obj i :=
  let P := chooseCommonPointField.{0, 0, 0} (space U)
  etaleCompactComplexHomologyIso P.carrier
    (EtaleSite.geometricPointStatement kLocal P.carrier (space U)) liftedRing
    ((liftedCoefficients).obj i) d

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
