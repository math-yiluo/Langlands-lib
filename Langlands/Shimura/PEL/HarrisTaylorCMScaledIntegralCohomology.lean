import Langlands.Shimura.PEL.HarrisTaylorCMScaledComplexStages
import Langlands.Shimura.PEL.HarrisTaylorCMScaledArtinLimit
import Langlands.Shimura.PEL.HarrisTaylorCMIntegralCohomologyLimit

/-! # Integral ordinary cohomology of the scaled Harris CM tower -/

noncomputable section

universe wT wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleGeometricDiagram ArtinComparison TopologicalDerivedSections
open Langlands.AlgebraicGeometry.PointTopology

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Global.FinitePlace ℚ)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "φ" => u.embedding

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ
set_option hygiene false in
local notation "level(" x ")" => (x).unop.level

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "complexCoefficients" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

set_option hygiene false in
local notation "complexBaseOver" => (cmScaledLevelForget D p ρ ⋙ complexOver).op
set_option hygiene false in
local notation "Xcl(" Z ")" => complexPoints ((complexOver).obj level(Z))
set_option hygiene false in
local notation "H(" Z "," i ")" => ordinaryCohomology Xcl(Z) R i
set_option hygiene false in
local notation "pointsMap(" a ")" => (schemePointTopCatFunctor ℂ ℂ).map
  ((complexBaseOver).map a).unop
set_option hygiene false in
local notation "topSystem(" Z ")" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z))
set_option hygiene false in
local notation "topStageIso(" Z ")" => cmHarrisScaledTopologicalStageIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid Z
set_option hygiene false in
local notation "stagePullback(" a ")" => cmHarrisScaledTopologicalStagePullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid a

/-- The pullback coefficient morphism on the inverse limits of the topological
stage systems of the complex tower. -/
def cmHarrisScaledIntegralCoefficientPullback {Z Z' : J} (a : Z ⟶ Z') :
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) pointsMap(a)).obj (limit topSystem(Z)) ⟶
      limit topSystem(Z') :=
  limitPullbackCoefficientMap R pointsMap(a) stagePullback(a)

set_option hygiene false in
local notation "integralMap(" a "," i ")" => cohomologyPullbackMap R pointsMap(a) i
  (cmHarrisScaledIntegralCoefficientPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ u existence geometry hRigid a)

variable (hunit : ∀ U : SmallCMLevel D, UnitIsIso ((complexOver).obj U) R)
  (hacyclic : ∀ U : SmallCMLevel D, HasAcyclicInverseImage ((complexOver).obj U) R)

variable [hs : ∀ U : SmallCMLevel D, HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj U).left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

private instance complexBaseLocallyOfFiniteType (Z : J) :
    LocallyOfFiniteType (((complexBaseOver).obj Z).unop).hom :=
  inferInstanceAs (LocallyOfFiniteType ((complexOver).obj level(Z)).hom)

set_option hygiene false in
local notation "het" => cmHarrisScaledComplexOverDiagram_etale D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

omit hs [HasDerivedCategory.{wR} (ModuleCat.{0} R)] in
include hunit hacyclic in
private theorem comparisonIsIso (i : ℕ) (x : J × ℕᵒᵖ) :
    IsIso ((cohomologyComparison ((complexOver).obj level(x.1)) R i).app
      ((complexCoefficients).obj x)) := by
  have hF : IsFiniteLocallyConstantEtaleSheaf ((complexCoefficients).obj x) :=
    cmHarrisComplexEtaleCoefficientSystem_isFiniteLocallyConstant D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ level(x.1) ρ p existence geometry
      (hRigid level(x.1)) x.2
  exact isIso_cohomologyComparison_of_unit_and_acyclic ((complexOver).obj level(x.1)) R
    ((complexCoefficients).obj x) (hunit level(x.1) _ hF) (hacyclic level(x.1) _ hF) i

set_option hygiene false in
local notation "compareAt(" i ")" => comparisonIsIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i
set_option hygiene false in
local notation "torsion(" i ")" => cmHarrisScaledTopologicalTorsionCohomology.{wT, wR} D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ p ρ existence
  geometry hRigid hunit hacyclic i
set_option hygiene false in
local notation "torsionStages(" i ")" => CategoryTheory.Functor.curry.obj torsion(i)

private def stageCohomologyIso (i : ℕ) (Z : J) :
    (torsionStages(i)).obj Z ≅ topSystem(Z) ⋙ H(Z, i) :=
  classicalStageCohomologyIso (hs := fun j => hs level(j)) complexBaseOver
    complexCoefficients het i compareAt(i) Z ≪≫
      CategoryTheory.Functor.isoWhiskerRight topStageIso(Z) H(Z, i)

set_option hygiene false in
local notation "stageIso(" i "," Z ")" => stageCohomologyIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i Z

private theorem stageCohomologyIso_map (i : ℕ) {Z Z' : J} (a : Z ⟶ Z') :
    (torsionStages(i)).map a ≫ (stageIso(i, Z')).hom =
      (stageIso(i, Z)).hom ≫ cohomologyPullbackOfDiagram R pointsMap(a) i stagePullback(a) := by
  let e (x : J) := classicalStageCohomologyIso (hs := fun j => hs level(j)) complexBaseOver
    complexCoefficients het i compareAt(i) x
  let ha := cmHarrisScaledComplexBase_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ p ρ existence geometry hRigid a
  let f := pointsMap(a)
  let b := classicalStagePullback complexBaseOver complexCoefficients a ha
  have hstage : (torsionStages(i)).map a ≫ (e Z').hom =
      (e Z).hom ≫ cohomologyPullbackOfDiagram R f i b :=
    classicalStageCohomologyIso_map (hs := fun j => hs level(j)) complexBaseOver
      complexCoefficients het i compareAt(i) a ha
  let α := topStageIso(Z)
  let β := topStageIso(Z')
  let HY := H(Z, i)
  let HX := H(Z', i)
  let P' := TopCat.Sheaf.pullback (ModuleCat.{0} R) f
  have hcoh : cohomologyPullbackOfDiagram R f i b ≫
      CategoryTheory.Functor.whiskerRight β.hom HX =
      CategoryTheory.Functor.whiskerRight α.hom HY ≫
        cohomologyPullbackOfDiagram R f i stagePullback(a) := by
    apply NatTrans.ext
    funext r
    let c := TopologicalDerivedSections.cohomologyPullback R f i
    change (c.app _ ≫ HX.map (b.app r)) ≫ HX.map (β.hom.app r) =
      HY.map (α.hom.app r) ≫ c.app _ ≫ HX.map
        (P'.map (α.inv.app r) ≫ b.app r ≫ β.hom.app r)
    have hn := c.naturality_assoc (α.hom.app r)
      (HX.map (P'.map (α.inv.app r) ≫ b.app r ≫ β.hom.app r))
    change HY.map (α.hom.app r) ≫ c.app _ ≫ _ =
       c.app _ ≫ HX.map (P'.map (α.hom.app r)) ≫ _ at hn
    rw [hn, Category.assoc, ← HX.map_comp, ← HX.map_comp, ← P'.map_comp_assoc,
      Iso.hom_inv_id_app, P'.map_id, Category.id_comp]
  change (torsionStages(i)).map a ≫ (e Z').hom ≫ CategoryTheory.Functor.whiskerRight β.hom HX =
    ((e Z).hom ≫ CategoryTheory.Functor.whiskerRight α.hom HY) ≫ _
  rw [← Category.assoc ((torsionStages(i)).map a), hstage]
  simpa only [Category.assoc] using congrArg ((e Z).hom ≫ ·) hcoh

set_option hygiene false in
local notation "stageLimit" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R)
set_option hygiene false in
local notation "torsionLimit(" i ")" => (torsionStages(i)) ⋙ stageLimit

private def integralCohomologyIsoApp (i : ℕ) (Z : J) :
    (H(Z, i)).obj (limit topSystem(Z)) ≅ (torsionLimit(i)).obj Z :=
  cmHarrisTopologicalIntegralCohomologyLimitIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q level(Z) u ρ p existence geometry
      (hRigid level(Z)) i ≪≫
    (stageLimit).mapIso (stageIso(i, Z)).symm

set_option hygiene false in
local notation "integralIso(" i "," Z ")" => integralCohomologyIsoApp D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i Z

private theorem integralCohomologyIsoApp_naturality (i : ℕ) {Z Z' : J} (a : Z ⟶ Z') :
    integralMap(a, i) ≫ (integralIso(i, Z')).hom =
      (integralIso(i, Z)).hom ≫ (torsionLimit(i)).map a := by
  let e (z : J) := stageIso(i, z)
  let b := cohomologyPullbackOfDiagram R pointsMap(a) i stagePullback(a)
  let m := (torsionStages(i)).map a
  have he : b ≫ (e Z').inv = (e Z).inv ≫ m := by
    apply (cancel_mono (e Z').hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      stageCohomologyIso_map D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q p ρ u existence geometry hRigid hunit hacyclic i a,
      Iso.inv_hom_id_assoc]
  let F := stageLimit
  let r := integralMap(a, i)
  let P := limit.post topSystem(Z) H(Z, i)
  let Q := limit.post topSystem(Z') H(Z', i)
  have hlim : P ≫ F.map b = r ≫ Q :=
    cohomologyLimitPost_pullback R pointsMap(a) i stagePullback(a)
  change r ≫ Q ≫ F.map (e Z').inv = (P ≫ F.map (e Z).inv) ≫ F.map m
  rw [← Category.assoc r, ← hlim]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, he]

/-- Ordinary cohomology of the integral topological coefficient system
as a functor of scaled levels, with the pullbacks on the limit sheaves. -/
def cmHarrisScaledIntegralCohomology (i : ℕ) : J ⥤ ModuleCat.{0} R where
  obj Z := (H(Z, i)).obj (limit topSystem(Z))
  map a := integralMap(a, i)
  map_id Z := by
    let e := integralIso(i, Z)
    apply (cancel_mono e.hom).mp
    change integralMap(𝟙 Z, i) ≫ e.hom = 𝟙 _ ≫ e.hom
    rw [integralCohomologyIsoApp_naturality, (torsionLimit(i)).map_id, Category.comp_id]
    exact (Category.id_comp e.hom).symm
  map_comp {X Y Z} a b := by
    let e (x : J) := integralIso(i, x)
    let F := torsionLimit(i)
    have hn {x y : J} (c : x ⟶ y) :
        integralMap(c, i) ≫ (e y).hom = (e x).hom ≫ F.map c :=
      integralCohomologyIsoApp_naturality D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i c
    apply (cancel_mono (e Z).hom).mp
    change integralMap(a ≫ b, i) ≫ (e Z).hom =
      (integralMap(a, i) ≫ integralMap(b, i)) ≫ (e Z).hom
    calc
      _ = (e X).hom ≫ F.map (a ≫ b) := hn (a ≫ b)
      _ = ((e X).hom ≫ F.map a) ≫ F.map b := by rw [F.map_comp, Category.assoc]
      _ = (integralMap(a, i) ≫ (e Y).hom) ≫ F.map b :=
        congrArg (· ≫ F.map b) (hn a).symm
      _ = _ := by
        rw [Category.assoc, ← hn b, ← Category.assoc]

/-- The projection-induced comparison from integral topological cohomology
to the inverse limit of torsion cohomologies is natural in the scaled level. -/
def cmHarrisScaledIntegralCohomologyIso (i : ℕ) :
    cmHarrisScaledIntegralCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i ≅
      cmHarrisScaledTopologicalAdicCohomology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ p ρ existence geometry hRigid hunit hacyclic i :=
  NatIso.ofComponents (fun Z => integralIso(i, Z)) (fun a =>
    integralCohomologyIsoApp_naturality D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i a)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
