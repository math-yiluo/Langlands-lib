import Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactDescent
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower

/-! # The smooth adelic action on analytic compact cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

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

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Shimura.Coefficients Langlands.Geometry EtalePullback

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
set_option quotPrecheck false in
local notation "levelSchemes" => (cmScaledLevelForget D p ρ ⋙ original).op
local notation "coefficientRing" => HarrisCoefficientIntegers K p
local notation "coefficients" => cmHarrisScaledCoefficientDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ
set_option quotPrecheck false in
local notation "smallIndex" => strongEtaleSmallIndexComparison.{0}

include existence geometry hRigid in
private theorem scaledLevelEtale {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    Etale ((levelSchemes).map a).unop :=
  cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelEtale" => scaledLevelEtale D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

include existence geometry hRigid in
private theorem scaledLevelFinite {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    IsFinite ((levelSchemes).map a).unop :=
  cmSchemeTower_map_isFinite_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelFinite" => scaledLevelFinite D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

local notation "stageSystem" X:max => EtalePullback.CoefficientDiagram.fiber
  (S := levelSchemes) (hS := levelEtale) (coefficients) (op X)
local notation "coefficientMap" a:max => EtalePullback.CoefficientDiagram.fiberMap
  (S := levelSchemes) (hS := levelEtale) (coefficients) a

local notation "fixedSystem" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p (harrisCoefficientPrime p)
  (harrisCoefficientPrime_ne_zero p) existence geometry (hRigid U)

open Langlands.Analytic.SchemeAnalytification
open Langlands.Shimura.RestrictedLevelColimit Langlands.Shimura.SmallLevelGaloisTower

local notation "fieldSeparated" => cmFieldSeparatedTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

omit [Module.Finite ℚ A] [IsUltrametricDist kLocal] [CompleteSpace kLocal] in
private theorem fieldSeparated_map_id_of_eq {U : SmallCMLevel D} (a : U ⟶ U)
    (ei : (original).map a = 𝟙 _) : (fieldSeparated).map a = 𝟙 _ := by
  let B := representedCMOverTower D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor (chosenCMLevelRepresentation D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q)
  let P := Over.pullback (cmFieldExtensionMap (F := F) kLocal)
  have he : B.map a = 𝟙 (B.obj U) := Over.OverMorphism.ext ei
  apply ObjectProperty.hom_ext
  exact (congrArg (fun b => P.map b) he).trans (P.map_id (B.obj U))

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

local notation "compactRestriction" => cmFieldAnalyticCompactComplexRestriction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal
local notation "compactAt" => cmHarrisScaledAnalyticCompactComplex D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ
local notation "compactMap" => cmHarrisScaledAnalyticCompactComplexMap D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 2200 in
/-- A scaled endomorphism whose transporter lies in the level acts by the identity on the
compact complexes of the Harris torsion system. -/
theorem cmHarrisScaledAnalyticCompactComplexMap_eq_id_of_mem (Y : CMScaledLevel D ρ p)
    (f : Y ⟶ Y) (hf : (CMScaledLevel.Hom.hom f).hom.element ∈ Y.level.obj.subgroup) :
    compactMap f = 𝟙 (compactAt Y) := by
  let a := CMScaledLevel.Hom.hom f
  let M := stageSystem Y
  let hEt : Etale ((original).map a) := (levelEtale) f.op
  let hFinite : IsFinite ((original).map a) := (levelFinite) f.op
  let : Etale ((original).map a) := hEt
  have ei : (original).map a = 𝟙 _ := cmSchemeTower_map_eq_id_of_mem D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q a hf
  have ed := fieldSeparated_map_id_of_eq D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q kLocal a ei
  let α := coefficientMap f.op
  let γ := Functor.whiskerLeft M
    (restrictionCongr coefficientRing ei ≪≫ restrictionId (ModuleCat.{0} coefficientRing)).hom
  have hCoeff : α = γ := by
    apply NatTrans.ext
    funext i
    have ht := cmHarrisTransportSheafMap_eq_of_mem D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid p ρ Y f hf
      (le_refl i.unop) ((original).map a) rfl ei
    rw [cmHarrisStageTransportMap] at ht
    let b := (restrictionCongr coefficientRing ei).hom.app (M.obj i)
    let c := (restrictionId (ModuleCat.{0} coefficientRing)).hom.app (M.obj i)
    change α.app i = b ≫ c ≫ (fixedSystem Y.level).map (𝟙 i) at ht
    exact ht.trans ((congrArg (fun e => b ≫ c ≫ e) ((fixedSystem Y.level).map_id i)).trans
      (congrArg (fun e => b ≫ e) (Category.comp_id c)))
  change compactRestriction a smallIndex coefficientRing hEt hFinite M M α = 𝟙 _
  rw [hCoeff]
  exact cmFieldAnalyticCompactComplexRestriction_id_of_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal smallIndex coefficientRing a hEt hFinite ei ed M

local notation "fixedLambda" l:max d:max => (fun U : SmallCMLevel D =>
  cmHarrisAnalyticLambdaCompactCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ U l d)
local notation "scaledLambda" l:max d:max => cmHarrisScaledAnalyticLambdaCompactCohomology D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal existence
  geometry hRigid p ρ l d
local notation "lambdaIso" => cmHarrisScaledAnalyticLambdaCompactCohomologyIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} coefficientRing

/-- Self-transport by an element of the level is trivial on the fixed `λ`-adic cohomology. -/
theorem cmHarrisScaledAnalyticLambdaCompactCohomology_levelTrivial (l : FinitePlacesAbove K p)
    (degree : ℕ) : CMScaledTransportLevelTrivial D ρ p (scaledLambda l degree)
      (fixedLambda l degree) (lambdaIso l degree) := by
  intro Y f hf
  let T : (ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} liftedRing)) ⥤
      ModuleCat.{1} (FiniteCompletion K l.1) :=
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} liftedRing) (degree : ℤ)) ⋙
      lim ⋙ ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)
  have hi := cmHarrisScaledAnalyticCompactComplexMap_eq_id_of_mem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ Y f hf
  have hm : (scaledLambda l degree).map f.op = 𝟙 ((scaledLambda l degree).obj (op Y)) :=
    (congrArg (fun b => T.map b) hi).trans (T.map_id (compactAt Y))
  simp only [cmScaledTransport, hm, Category.id_comp, Iso.inv_hom_id]

local notation "tower" => cmHarrisAnalyticLambdaCompactCohomologyTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

/-- The descended analytic-presheaf action of each transporter in its own level is trivial. -/
theorem cmHarrisAnalyticLambdaCompactCohomologyTower_isLevelTrivial (l : FinitePlacesAbove K p)
    (degree : ℕ) : IsLevelTrivial (tower l degree) :=
  isLevelTrivial_cmScaledDescent D ρ p (harrisCoefficientPrime_ne_zero_completion p l)
    (cmHarrisScaledAnalyticLambdaCompactCohomology_raise D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree)
    (cmHarrisScaledAnalyticLambdaCompactCohomology_shift D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree)
    (cmHarrisScaledAnalyticLambdaCompactCohomology_levelTrivial D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree)

/-- The colimit of the normalized compact cohomology presheaf, with the smooth action of the
finite adelic points given by `g ↦ op g⁻¹` on the opposite group of transporters. -/
def cmHarrisAnalyticLambdaCompactTowerAction (l : FinitePlacesAbove K p) (degree : ℕ) :
    SmoothRep.{0, 0, 1} (FiniteCompletion K l.1) D.rationalInvolution.FiniteAdelicPoints :=
  (smoothRepPullback (FiniteCompletion K l.1) (inverseOppositeHom D.rationalInvolution)
      (continuous_inverseOppositeHom D.rationalInvolution)).obj
    (smoothRep (tower l degree)
      (cmHarrisAnalyticLambdaCompactCohomologyTower_isLevelTrivial D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree))

open Langlands.Shimura.CompactOpenLevel (inverseOpposite mem_inverseOpposite)
open Langlands.Shimura.LevelHecke (fixedVectorsFunctor LevelHeckeAlgebra heckeModuleFunctor)

local notation "towerAction" l:max d:max => cmHarrisAnalyticLambdaCompactTowerAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal existence
  geometry hRigid p ρ l d

/-- The colimit leg from the cohomology of `U` takes values in the vectors fixed by its
ordinary compact open subgroup. -/
def cmHarrisAnalyticLambdaCompactTowerFixedLeg (l : FinitePlacesAbove K p) (degree : ℕ)
    (U : SmallCMLevel D) :
    (tower l degree).obj (op U) ⟶
      (fixedVectorsFunctor (FiniteCompletion K l.1) (inverseOpposite U.obj).subgroup).obj
        (towerAction l degree) := by
  apply ModuleCat.ofHom
  refine LinearMap.codRestrict _ (ι (tower l degree) U).hom fun x => ?_
  apply (Representation.mem_invariants _ _).mpr
  intro g
  have hg : MulOpposite.op (g : D.rationalInvolution.FiniteAdelicPoints)⁻¹ ∈ U.obj.subgroup :=
    (mem_inverseOpposite _ _).1 g.property
  exact translate_ι_apply_of_mem (tower l degree)
    (cmHarrisAnalyticLambdaCompactCohomologyTower_isLevelTrivial D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l degree)
    hg x

/-- The ordinary level-fixed vectors of the analytic compact tower as a module over
the level Hecke algebra. -/
def cmHarrisAnalyticLambdaCompactTowerHeckeModule (l : FinitePlacesAbove K p) (degree : ℕ)
    (U : SmallCMLevel D) :
    ModuleCat.{1} (LevelHeckeAlgebra (FiniteCompletion K l.1) (inverseOpposite U.obj).subgroup) :=
  (heckeModuleFunctor (FiniteCompletion K l.1) (inverseOpposite U.obj).subgroup).obj
    (towerAction l degree)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
