import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSmoothCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticEtaleLevels
import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransportLaws
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower
import Langlands.Cohomology.SemilinearQuasiEtaleConstantPresheaf

/-! # The adelic tower of smooth unramified cohomology with constant coefficients

The local analytic CM tower over the finite-place completion, as a diagram of Hausdorff
analytic spaces with étale transporters. Its smooth cohomology with constant coefficients after
scalar extension to the completed maximal unramified extension is a presheaf on the small
levels. Elements of a level act trivially on it, and its colimit over the small levels is a
smooth representation of the finite adelic points with a commuting action of the unramified
Galois group.
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite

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
open Langlands.Analytic.CompatibleAtlasPresentation
  (localizedSaturationFunctor localizedSaturationEquivalence localizedSaturationEquivalence_functor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale
  StrongEtaleSmallIndexComparisonStatement)
open Langlands.Analytic.SchemeAnalytification
open Langlands.Global.FiniteCompletion
open Langlands.Sheaf.Equivariant
open Langlands.Shimura.Coefficients
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
open Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

variable (v : Global.FinitePlace F)

local notation "K₀" => unramifiedBaseAnalyticField v
local notation "fieldInclusion" => unramifiedAnalyticFieldInclusion v
local notation "galois" => UnramifiedGaloisGroup v

local notation "schemes" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "baseTower" => cmUnramifiedBaseAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "compatibleBaseTower" => cmUnramifiedCompatibleBaseAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

local notation "hausdorffTower" => cmUnramifiedHausdorffBaseAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

/-- A transporter whose scheme map is the identity acts by the identity on the tower of
Hausdorff analytic spaces. The base-changed separated scheme map is then the identity, hence so
are its analytification and the corresponding compatible arrow. -/
theorem cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id {U : SmallCMLevel D} (a : U ⟶ U)
    (ei : (schemes).map a = 𝟙 _) : (hausdorffTower).map a = 𝟙 _ := by
  let := unramifiedBaseNormedField v
  let := unramifiedBase_ultrametric v
  let := unramifiedBase_complete v
  let B := representedCMOverTower D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor (chosenCMLevelRepresentation D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
  let P := Over.pullback (cmFieldExtensionMap (F := F) (Global.FiniteCompletion F v))
  have he : B.map a = 𝟙 (B.obj U) := Over.OverMorphism.ext ei
  have hs : (cmFieldSeparatedTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q (Global.FiniteCompletion F v)).map a = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    exact (congrArg (fun b => P.map b) he).trans (P.map_id (B.obj U))
  have hb : (baseTower).map a = 𝟙 _ := by
    change (localizedAnalytification (Global.FiniteCompletion F v)).map
      ((cmFieldSeparatedTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q (Global.FiniteCompletion F v)).map a) = 𝟙 _
    rw [hs, CategoryTheory.Functor.map_id]
  apply ObjectProperty.hom_ext
  change (compatibleBaseTower).map a = 𝟙 _
  rw [CategoryTheory.Functor.comp_map, hb, CategoryTheory.Functor.map_id]
  rfl

/-- An element of a small level acts by the identity on the tower of Hausdorff analytic
spaces. -/
theorem cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id_of_mem {U : SmallCMLevel D}
    (a : U ⟶ U) (ha : a.hom.element ∈ U.obj.subgroup) : (hausdorffTower).map a = 𝟙 _ :=
  cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v a
    (cmSchemeTower_map_eq_id_of_mem D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q a ha)

variable (hEt : ∀ {U V : SmallCMLevel D} (a : V ⟶ U),
  Etale ((cmSchemeTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q).map a))
  (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

include hEt hSmall in
/-- If the transporters of the represented scheme tower are étale, the transporters of the local
CM tower of saturated presentations over the finite-place completion are étale: this is the
étale slice `cmFieldAnalyticEtaleLevels`. -/
theorem cmUnramifiedBaseAnalyticTower_map_etale {V U : SmallCMLevel D} (a : V ⟶ U) :
    @etale.{0, 0} (Global.FiniteCompletion F v) (unramifiedBaseNormedField v).toNormedField
      (unramifiedBase_ultrametric v) (unramifiedBase_complete v) _ _ ((baseTower).map a) := by
  let := unramifiedBaseNormedField v
  let := unramifiedBase_ultrametric v
  let := unramifiedBase_complete v
  exact ((cmFieldAnalyticEtaleLevels D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q (Global.FiniteCompletion F v) hEt hSmall U).obj (Over.mk a)).prop

local notation "hausdorffTowerEtale" => etale_lift_saturationInverse_map (K := K₀) (baseTower)
  (cmUnramifiedBaseAnalyticTower_map_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v hEt hSmall)
  (cmUnramifiedCompatibleBaseAnalyticTower_t2Space D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v)

variable (hc : CoefficientActionContinuityStatement.{0, 0, 0})
  (hE : GroundFieldExtensionEtaleStatement.{0, 0, 0})
  (ref : ∀ U : SmallCMLevel D, (semilinearCompactLiftSystem
    ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v hc).obj U).obj.ρAut).HasFiniteEquivariantRefinements
      (varyingFieldTwistedQuasiEtaleTopology
        ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v hc).obj U).obj.ρAut))
  (R : Type) [CommRing R]

/-- The smooth cohomology with constant coefficients of the local analytic CM tower after
scalar extension to the completed maximal unramified extension, as a presheaf on the small
levels with values in functors from modules to smooth representations of the unramified
Galois group. At `U` a module `N` goes to the degree-`d` smooth cohomology of the constant
smooth sheaf of `N` on the scalar extension of the level-`U` space of
`cmUnramifiedHausdorffBaseAnalyticTower`; a transporter
acts by the pullback map along its étale analytic map. Scalars are in the universe-one copy
`ULift R` of `R`. -/
def cmUnramifiedConstantSmoothCohomologyPresheaf (d : ℕ) :
    (SmallCMLevel D)ᵒᵖ ⥤
      (ModuleCat.{1} (ULift.{1, 0} R) ⥤ SmoothRep.{1, 0, 1} (ULift.{1, 0} R) galois) :=
  coefficientConstantSmoothCohomologyPresheaf.{0, 0, 0, 0} (ULift.{1, 0} R) fieldInclusion hc
    galois (unramifiedIsometricGaloisAction v) (unramifiedIsometricGaloisAction_orbitContinuous v)
    hE hausdorffTower
    hausdorffTowerEtale ref d

local notation "constantPresheaf" => cmUnramifiedConstantSmoothCohomologyPresheaf D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q v hEt hSmall hc hE
  ref R

/-- An element of a small level acts by the identity on the constant-coefficient cohomology
presheaf. -/
theorem cmUnramifiedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem (d : ℕ)
    {U : SmallCMLevel D} (a : U ⟶ U) (ha : a.hom.element ∈ U.obj.subgroup) :
    (constantPresheaf d).map a.op = 𝟙 _ :=
  coefficientConstantSmoothCohomologyPresheaf_map_eq_id.{0, 0, 0, 0} (ULift.{1, 0} R)
    fieldInclusion hc galois (unramifiedIsometricGaloisAction v)
    (unramifiedIsometricGaloisAction_orbitContinuous v) hE hausdorffTower hausdorffTowerEtale ref
    d a
    (cmUnramifiedHausdorffBaseAnalyticTower_map_eq_id_of_mem D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v a ha)

/-- The constant-coefficient cohomology of the levels with coefficients in a fixed module `N`,
as a presheaf on the small levels of modules with an action of the unramified Galois group. -/
def cmUnramifiedConstantSmoothCohomologyLevels (d : ℕ) (N : ModuleCat.{1} (ULift.{1, 0} R)) :
    (SmallCMLevel D)ᵒᵖ ⥤ Action (ModuleCat.{1} (ULift.{1, 0} R)) galois :=
  constantPresheaf d ⋙ (CategoryTheory.evaluation _ _).obj N ⋙
    (smoothRepProperty.{1, 0, 1} (ULift.{1, 0} R) galois).ι ⋙
      Rep.RepToAction (ULift.{1, 0} R) galois

local notation "levels" => cmUnramifiedConstantSmoothCohomologyLevels D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v hEt hSmall hc hE ref R

/-- Elements of each small level act trivially on the level presheaf. -/
theorem cmUnramifiedConstantSmoothCohomologyLevels_isLevelTrivial (d : ℕ)
    (N : ModuleCat.{1} (ULift.{1, 0} R)) : IsLevelTrivial (levels d N) := by
  intro U k hk
  change (Rep.RepToAction (ULift.{1, 0} R) galois).map
    ((smoothRepProperty.{1, 0, 1} (ULift.{1, 0} R) galois).ι.map
      (((constantPresheaf d).map (restrictedSelfArrow _ U k hk).op).app N)) = 𝟙 _
  rw [cmUnramifiedConstantSmoothCohomologyPresheaf_map_eq_id_of_mem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q v hEt hSmall hc hE ref R d
    (restrictedSelfArrow _ U k hk) hk]
  rw [NatTrans.id_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

variable [Module.Finite ℚ A]

/-- The colimit over the small levels of the constant-coefficient smooth unramified cohomology
with coefficients in `N`: a smooth representation of the finite adelic points, on which `g`
acts through the transporter with element `op g⁻¹`, with the commuting action of the unramified
Galois group through its action at every level. -/
def cmUnramifiedConstantSmoothCohomologyTowerAction (d : ℕ) (N : ModuleCat.{1} (ULift.{1, 0} R)) :
    Action (SmoothRep.{1, 0, 1} (ULift.{1, 0} R) D.rationalInvolution.FiniteAdelicPoints) galois :=
  smoothRepActionPullback (levels d N)
    (cmUnramifiedConstantSmoothCohomologyLevels_isLevelTrivial D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v hEt hSmall hc hE ref R d N)
    (inverseOppositeHom D.rationalInvolution) (continuous_inverseOppositeHom D.rationalInvolution)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
