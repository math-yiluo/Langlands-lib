import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientCohomology
import Langlands.Geometry.EtaleInverseImageLinear
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # The analytic compact complex as a functor of the coefficient system -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Analytic.SchemeAnalytification Langlands.Analytic.SaturatedAtlasPresentation

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

/-- Pullback and analytification of module coefficients preserve their addition. -/
instance analyticCoefficientPullback_additive (k : Type) [NontriviallyNormedField k]
    [IsUltrametricDist k] [CompleteSpace k]
    (X : (separatedLocallyFiniteTypeOver k).FullSubcategory) {S : Scheme.{0}}
    (p : X.obj.left ⟶ S) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})
    (R : Type) [CommRing R] : (analyticCoefficientPullback k X p hSmall R).Additive := by
  let : HasSheafify (etaleTopology ((localizedAnalytification k).obj X)) (ModuleCat.{1} R) :=
    have := Langlands.Sheaf.Equivariant.Analytic.etaleSite_essentiallySmall_points.{0, 0, 0}
      ((localizedAnalytification k).obj X)
    moduleSiteHasSheafify _ R
  let := moduleHasLeftKanExtensions (separatedEtaleAnalytification k X hSmall).op R
  have : (restrictAlgebraicEtaleSheaf k X (ModuleCat.{1} R)).Additive := ⟨rfl⟩
  have : (separatedAnalyticEtaleDirectImage k X hSmall (ModuleCat.{1} R)).Additive := ⟨rfl⟩
  have : (separatedAnalyticEtaleInverseImage k X hSmall (ModuleCat.{1} R)).Additive :=
    (separatedAnalyticEtaleAdjunction k X hSmall (ModuleCat.{1} R)).left_adjoint_additive
  have : (Langlands.Sheaf.moduleSheafUniverseLift X.obj.left.smallEtaleTopology R).Additive := by
    constructor
    intro _ _ f g
    apply Sheaf.hom_ext
    ext U x
    rfl
  unfold analyticCoefficientPullback analyticEtaleSheaf
  infer_instance

open Langlands.Sheaf.Equivariant.Analytic
open Langlands.Cohomology

universe w

private theorem etaleCompactComplex_additive {k : Type} [NormedField k]
    [IsUltrametricDist k] [CompleteSpace k]
    {X : LocalizedCategory.{0, 0, 0} (K := k)}
    (L : Type 1) [NormedField L] [NormedAlgebra k L]
    (h : ∀ x : (localizedFieldPointFunctor L).obj X, EtaleSite.PointAxioms L x)
    (R : Type 1) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{1} R)] :
    (etaleCompactComplex L h R).Additive := by
  unfold etaleCompactComplex DiscreteSheafDerivedComplex.sheafCompactComplex DerivedPlus.derivedComplex
  infer_instance

private theorem etaleCoefficientULift_additive {k : Type} [NormedField k] [IsUltrametricDist k]
    [CompleteSpace k] (X : LocalizedCategory.{0, 0, 0} (K := k)) (R : Type) [CommRing R] :
    (etaleCoefficientULift X R).Additive := ⟨rfl⟩

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.Global AdelicFunctoriality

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

variable (U : SmallCMLevel D) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})
  (R : Type) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))]

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "analyticCoefficients" => cmFieldAnalyticCoefficientPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall R
local notation "space" => Functor.obj anTower U
set_option quotPrecheck false in
local notation "Modules" => ModuleCat.{1} (ULift.{1, 0} R)
local notation "sourceSite" => Scheme.smallEtaleTopology (Functor.obj original U)

/-- The compact complex of the analytic pullback of a single algebraic module sheaf. -/
def cmFieldAnalyticCompactCoefficientFunctor :
    Sheaf sourceSite (ModuleCat.{0} R) ⥤ DerivedCategory.Plus Modules :=
  let P := chooseCommonPointField.{0, 0, 0} space
  analyticCoefficients ⋙ etaleCoefficientULift space R ⋙
    etaleCompactComplex P.carrier (EtaleSite.geometricPointStatement kLocal P.carrier space)
      (ULift.{1, 0} R)

local notation "compactCoefficients" => cmFieldAnalyticCompactCoefficientFunctor D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall R

instance : (compactCoefficients).Additive := by
  have : (analyticCoefficients).Additive := by
    unfold cmFieldAnalyticCoefficientPullback
    exact analyticCoefficientPullback_additive kLocal _ _ hSmall R
  have := etaleCoefficientULift_additive space R
  have := etaleCompactComplex_additive (chooseCommonPointField.{0, 0, 0} space).carrier
    (EtaleSite.geometricPointStatement kLocal _ space) (ULift.{1, 0} R)
  unfold cmFieldAnalyticCompactCoefficientFunctor
  infer_instance

/-- Maps of coefficient systems act on the analytic compact complexes at every stage. -/
def cmFieldAnalyticCompactComplexOfFunctor :
    (ℕᵒᵖ ⥤ Sheaf sourceSite (ModuleCat.{0} R)) ⥤ ℕᵒᵖ ⥤ DerivedCategory.Plus Modules :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj compactCoefficients

local notation "compactSystems" => cmFieldAnalyticCompactComplexOfFunctor D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall R

/-- On objects this is the compact complex of the original system. -/
theorem cmFieldAnalyticCompactComplexOfFunctor_obj
    (M : ℕᵒᵖ ⥤ Sheaf sourceSite (ModuleCat.{0} R)) :
    (compactSystems).obj M = cmFieldAnalyticCompactComplexOf D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal U hSmall R M := rfl

instance : (compactSystems).Additive := by
  unfold cmFieldAnalyticCompactComplexOfFunctor
  infer_instance

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
