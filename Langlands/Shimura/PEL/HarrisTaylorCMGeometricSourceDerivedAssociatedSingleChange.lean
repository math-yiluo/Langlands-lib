import Langlands.Shimura.PEL.HarrisTaylorCMGeometricSourceDerivedChange

/-! # Derived change of CM source cover for the associated diagram in one degree -/

noncomputable section

universe u uI vI wC wS wK wL wM

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Sheaf Langlands.Cohomology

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

local notation "schemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "X" => Functor.obj (schemes q) U
local notation "J" => Scheme.smallEtaleTopology X
local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "coefficients" => cmHarrisCoefficientDiagram D ρ p U m hm
local notation "covers" => cmHarrisGeometricCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "coverProperty" => cmHarrisGeometricCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid

local notation "system" => cmHarrisGeometricAssociatedCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "source" k => cmHarrisGeometricAssociatedCoefficientSourceSystem D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid k
local notation "constantSource" k => cmHarrisGeometricConstantCoefficientSourceSystem D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid k
local notation "sourceTrivialization" k => cmHarrisGeometricAssociatedCoefficientSourceTrivialization D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid k
local notation "groups" => cmHarrisCoefficientGroups D ρ p U m hm
local notation "coefficientCategory" => EquivariantDiagram groups (ModuleCat.{0} Rcoeff)
local notation "sourceCategory" k =>
  (Under k ⥤ Sheaf ((J).over ((covers).obj.obj k)) (ModuleCat.{0} Rcoeff))
local notation "mixedCategory" k "," l =>
  (Under l ⥤ Sheaf ((J).over ((covers).obj.obj k)) (ModuleCat.{0} Rcoeff))
local notation "associatedSourceFunctor" k =>
  etaleAssociatedSourceSystemFunctor X covers coverProperty k
local notation "constantSourceFunctor" k => etaleConstantSourceSystemFunctor X covers k
local notation "derivedCoefficient" d =>
  (DerivedCategory.singleFunctor coefficientCategory d).obj coefficients

attribute [local instance] etaleAssociatedSourceSystemFunctorPreservesFiniteLimits
  etaleAssociatedSourceSystemFunctorPreservesFiniteColimits

variable [HasDerivedCategory.{wC}
  (EquivariantDiagram (cmHarrisCoefficientGroups D ρ p U m hm)
    (ModuleCat.{0} (HarrisCoefficientIntegers K p)))]

section SourceChange

variable {k l : ℕᵒᵖ}
variable [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf
    ((Scheme.smallEtaleTopology
      (Functor.obj (cmGeometricSchemeTower D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q) U)).over
      ((cmHarrisGeometricCoefficientEtaleDiagram D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm
        existence geometry hRigid).obj.obj k))
    (ModuleCat.{0} (HarrisCoefficientIntegers K p)))]
variable [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf
    ((Scheme.smallEtaleTopology
      (Functor.obj (cmGeometricSchemeTower D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q) U)).over
      ((cmHarrisGeometricCoefficientEtaleDiagram D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm
        existence geometry hRigid).obj.obj l))
    (ModuleCat.{0} (HarrisCoefficientIntegers K p)))]
variable [HasDerivedCategory.{wM}
  (Under l ⥤ Sheaf
    ((Scheme.smallEtaleTopology
      (Functor.obj (cmGeometricSchemeTower D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q) U)).over
      ((cmHarrisGeometricCoefficientEtaleDiagram D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm
        existence geometry hRigid).obj.obj k))
    (ModuleCat.{0} (HarrisCoefficientIntegers K p)))]

local notation "derivedAssociatedAt" i => cmHarrisGeometricAssociatedCoefficientSourceDerivedFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid i
local notation "derivedConstantAt" i => cmHarrisGeometricConstantCoefficientSourceDerivedFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid i
local notation "derivedEvaluationAt" i => cmHarrisGeometricAssociatedCoefficientSourceDerivedTrivialization D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid i
local notation "ordinaryRestriction" f => cmHarrisGeometricCoefficientSourceRestriction D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f
local notation "ordinaryReindex" f => cmHarrisGeometricCoefficientSourceReindex D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f
local notation "ordinaryAssociatedChange" f => cmHarrisGeometricAssociatedCoefficientSourceChangeIso D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f
local notation "ordinaryConstantChange" f => cmHarrisGeometricConstantCoefficientSourceChangeIso D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f

local notation "derivedRestriction" f => cmHarrisGeometricCoefficientSourceRestrictionDerivedFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f
local notation "derivedReindex" f => cmHarrisGeometricCoefficientSourceReindexDerivedFunctor D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f

local notation "derivedAssociatedChange" f => cmHarrisGeometricAssociatedCoefficientSourceDerivedChangeIso D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f

local notation "derivedConstantChange" f => cmHarrisGeometricConstantCoefficientSourceDerivedChangeIso D C
  preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid f

/-- The generic single-degree formula of the étale source change, with each
component written as the `hom` or `inv` of a component isomorphism `Iso.app`. -/
private theorem associatedChange_app_single_hom
    (S : Scheme.{u}) {Rg : Type u} [CommRing Rg]
    {Ix : Type uI} [Category.{vI} Ix] {Dg : Ix ⥤ GrpCat.{u}}
    (Y : EquivariantDiagram Dg S.Etale)
    (hY : ∀ a, IsFiniteGeometricTorsor S (Y.action a)) {i j : Ix}
    [HasDerivedCategory.{wK}
      (Under i ⥤ Sheaf (S.smallEtaleTopology.over (Y.obj.obj i)) (ModuleCat.{u} Rg))]
    [HasDerivedCategory.{wL}
      (Under j ⥤ Sheaf (S.smallEtaleTopology.over (Y.obj.obj j)) (ModuleCat.{u} Rg))]
    [HasDerivedCategory.{wM}
      (Under j ⥤ Sheaf (S.smallEtaleTopology.over (Y.obj.obj i)) (ModuleCat.{u} Rg))]
    [HasDerivedCategory.{wC} (EquivariantDiagram Dg (ModuleCat.{u} Rg))]
    (f : i ⟶ j) (N : EquivariantDiagram Dg (ModuleCat.{u} Rg)) (n : ℤ) :
    ((etaleAssociatedSourceDerivedChangeIso S Y hY f).app
        ((DerivedCategory.singleFunctor (EquivariantDiagram Dg (ModuleCat.{u} Rg)) n).obj N)).hom =
      (etaleSourceRestrictionDerivedFunctor S Y f).map
          (((etaleAssociatedSourceSystemFunctor S Y hY j).mapDerivedCategorySingleFunctor n).app N).hom ≫
        (((sourceSliceRestriction S.smallEtaleTopology (ModuleCat.{u} Rg) Y.obj f).mapDerivedCategorySingleFunctor n).app
          ((etaleAssociatedSourceSystemFunctor S Y hY j).obj N)).hom ≫
        (DerivedCategory.singleFunctor (Under j ⥤ Sheaf ((S.smallEtaleTopology).over (Y.obj.obj i)) (ModuleCat.{u} Rg)) n).map
          ((etaleAssociatedSourceChangeFunctorIso S Y hY f).app N).hom ≫
        (((sourceSliceReindex S.smallEtaleTopology (ModuleCat.{u} Rg) Y.obj f).mapDerivedCategorySingleFunctor n).app
          ((etaleAssociatedSourceSystemFunctor S Y hY i).obj N)).inv ≫
        (etaleSourceReindexDerivedFunctor S Y f).map
          (((etaleAssociatedSourceSystemFunctor S Y hY i).mapDerivedCategorySingleFunctor n).app N).inv :=
  etaleAssociatedSourceDerivedChangeIso_hom_app_single S Y hY f N n

/-- On the actual Harris coefficient diagram in any single degree, recover
exactly the published ordinary source change, including its reduction maps. -/
theorem cmHarrisGeometricAssociatedCoefficientSourceDerivedChangeIso_hom_app_single
    (f : k ⟶ l) (d : ℤ) :
    (derivedAssociatedChange f).hom.app (derivedCoefficient d) =
      (derivedRestriction f).map
          (((associatedSourceFunctor l).mapDerivedCategorySingleFunctor d).hom.app coefficients) ≫
        ((ordinaryRestriction f).mapDerivedCategorySingleFunctor d).hom.app (source l) ≫
        (DerivedCategory.singleFunctor (mixedCategory k, l) d).map
          (ordinaryAssociatedChange f).hom ≫
        ((ordinaryReindex f).mapDerivedCategorySingleFunctor d).inv.app (source k) ≫
        (derivedReindex f).map
          (((associatedSourceFunctor k).mapDerivedCategorySingleFunctor d).inv.app coefficients) :=
  @_root_.id (((derivedAssociatedChange f).app (derivedCoefficient d)).hom =
      (derivedRestriction f).map
          (((associatedSourceFunctor l).mapDerivedCategorySingleFunctor d).app coefficients).hom ≫
        (((ordinaryRestriction f).mapDerivedCategorySingleFunctor d).app (source l)).hom ≫
        (DerivedCategory.singleFunctor (mixedCategory k, l) d).map
          (ordinaryAssociatedChange f).hom ≫
        (((ordinaryReindex f).mapDerivedCategorySingleFunctor d).app (source k)).inv ≫
        (derivedReindex f).map
          (((associatedSourceFunctor k).mapDerivedCategorySingleFunctor d).app coefficients).inv)
    (associatedChange_app_single_hom X covers coverProperty f coefficients d)

end SourceChange

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
