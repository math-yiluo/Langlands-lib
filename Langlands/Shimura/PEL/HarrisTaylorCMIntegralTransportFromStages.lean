import Langlands.Shimura.PEL.HarrisTaylorCMCompletedScaledBettiComparison
import Langlands.Cohomology.TopologicalCoefficientLimitTransport
import Langlands.Cohomology.DiscreteProductModuleSheafTransportSections

/-! # Integral coefficient transport and its torsion projections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Topology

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
open ArtinComparison TopologicalDerivedSections DiscreteProductModuleSheaf
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global AdelicFunctoriality
open Langlands.Topology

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

local instance instIntegralTransportIndexTopology : TopologicalSpace u.index := ⊥
local instance instIntegralTransportIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance instIntegralTransportIndexFinite : Finite u.index := u.finite_index
local instance instIntegralTransportDomainConnected : LocallyConnectedSpace C.Domain :=
  Langlands.Shimura.CentralSimpleUnitaryData.locallyConnectedSpace_harrisDomain D C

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
local notation "complexBaseOver" => (cmScaledLevelForget D p ρ ⋙ complexOver).op
set_option hygiene false in
local notation "Xcl(" Z ")" => complexPoints ((complexOver).obj level(Z))
set_option hygiene false in
local notation "pointsMap(" a ")" => (schemePointTopCatFunctor ℂ ℂ).map
  ((complexBaseOver).map a).unop

set_option hygiene false in
local notation "topSystem(" Z ")" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z))
set_option hygiene false in
local notation "aI(" a ")" => cmHarrisScaledIntegralCoefficientPushforward D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid a
set_option hygiene false in
local notation "smallArrow(" a ")" => CMScaledLevel.Hom.hom (a).unop
set_option hygiene false in
local notation "power(" Z "," Z' ")" =>
  harrisCoefficientPrime p ^ ((Z).unop.scale - (Z').unop.scale)

set_option hygiene false in
local notation "B(" Z ")" => cmHarrisComplexPoints D C level(Z)
set_option hygiene false in
local notation "e(" Z ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u level(Z)
set_option hygiene false in
local notation "pre(" a "," O ")" => (Opens.map pointsMap(a)).obj O
set_option hygiene false in
local notation "U(" Z "," O "," j ")" =>
  productComponentOpen (X := Xcl(Z)) (Y := B(Z)) (e(Z)) O j
set_option hygiene false in
local notation "preB(" a "," V ")" => (Opens.map ((cmHarrisComplexPointTower D C).map
  smallArrow(a))).obj V
set_option hygiene false in
local notation "cop(" a ")" => cmHarrisComplexUniformization_copyInclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u smallArrow(a)
set_option hygiene false in
local notation "α(" Z "," O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p
  existence geometry (hRigid level(Z)) u O
set_option hygiene false in
local notation "β(" Z "," O ")" => cmHarrisTopologicalCoefficientSectionProductIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p
  existence geometry (hRigid level(Z)) u O
set_option hygiene false in
local notation "stage(" a ")" => cmHarrisScaledTopologicalStagePullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid a
set_option hygiene false in
local notation "dir(" a ")" => TopCat.Sheaf.pushforward (ModuleCat.{0} R) pointsMap(a)
set_option hygiene false in
local notation "Aint(" Z ")" => limit topSystem(Z)
set_option hygiene false in
local notation "IL(" Z "," O ")" => cmHarrisIntegralBettiLocalSections D C ρ p level(Z)
  (O : Set B(Z))

variable {Z Z' : J} (a : Z ⟶ Z')

/-- The direct-image form of the topological map at one torsion stage. -/
def cmHarrisScaledTopologicalStagePushforward (i : ℕᵒᵖ) :
    (topSystem(Z)).obj i ⟶ (dir(a)).obj ((topSystem(Z')).obj i) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) pointsMap(a)).homEquiv
    _ _) ((stage(a)).app i)

set_option hygiene false in
local notation "aStage(" a "," i ")" => cmHarrisScaledTopologicalStagePushforward D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid a i

/-- Projecting the integral direct-image map recovers the direct-image map at
that torsion stage. -/
@[reassoc]
theorem cmHarrisScaledIntegralCoefficientPushforward_π (i : ℕᵒᵖ) :
    aI(a) ≫ (dir(a)).map (limit.π topSystem(Z') i) = limit.π topSystem(Z) i ≫ aStage(a,i) :=
  limitPullbackCoefficientMap_homEquiv_π R pointsMap(a) stage(a) i

/-- Pull back an integral Betti section to the corresponding copy of the
preimage of the open under the complex scheme map. -/
def cmHarrisScaledIntegralBettiComponentPullback (O : Opens Xcl(Z)) (j : u.index) :
    IL(Z,U(Z,O,j)) →ₗ[R] IL(Z',U(Z',pre(a,O),j)) :=
  (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p level(Z')
      (preB(a,U(Z,O,j))).1
      (productComponentOpen_preimage (X := Xcl(Z')) (Y := B(Z'))
        (X' := Xcl(Z)) (Y' := B(Z)) (e(Z')) (e(Z)) cop(a) O j).ge).comp
    (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p a.unop (U(Z,O,j)))

set_option hygiene false in
local notation "bI(" a "," O "," j ")" => cmHarrisScaledIntegralBettiComponentPullback D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ u a O j
set_option hygiene false in
local notation "red(" Z "," O "," i ")" => cmHarrisBettiLatticeReduce D C ρ p level(Z)
  (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) O (i : ℕᵒᵖ).unop

/-- On sections that come from the integral system, each torsion stage
transporter agrees with the reduction of the integral Betti transporter. -/
def CMHarrisStageSectionTransportStatement : Prop :=
  ∀ {Z Z' : J} (a : Z ⟶ Z') (O : Opens Xcl(Z)) (i : ℕᵒᵖ)
    (s : (Aint(Z)).obj.obj (op O)) (j : u.index),
    (β(Z',pre(a,O))).hom.app i
      ((aStage(a,i)).hom.app (op O) ((limit.π topSystem(Z) i).hom.app (op O) s)) j =
    red(Z',U(Z',pre(a,O),j),i) (bI(a,O,j) ((α(Z,O)).hom s j))

set_option hygiene false in
local notation "stageStatement" => CMHarrisStageSectionTransportStatement D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid

/-- Agreement after every reduction determines the map on the integral Betti
sections. -/
theorem cmHarrisScaledIntegralCoefficientPushforward_component
    (hstage : stageStatement) (O : Opens Xcl(Z)) (s : (Aint(Z)).obj.obj (op O)) (j : u.index) :
    (α(Z',pre(a,O))).hom ((aI(a)).hom.app (op O) s) j =
      bI(a,O,j) ((α(Z,O)).hom s j) := by
  apply (cmHarrisBettiSectionLimitEquiv D C ρ p level(Z') (U(Z',pre(a,O),j))).injective
  apply Subtype.ext
  funext i
  have hproj := cmHarrisTopologicalIntegralSectionsIso_proj D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q level(Z') ρ p
    existence geometry (hRigid level(Z')) u (pre(a,O)) i
  have hprojJ := congrArg (fun r => r ((aI(a)).hom.app (op O) s) j) hproj
  have hmap := cmHarrisScaledIntegralCoefficientPushforward_π D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid a i
  have hmapS := congrArg (fun r => r.hom.app (op O) s) hmap
  change (limit.π topSystem(Z') i).hom.app (op pre(a,O)) ((aI(a)).hom.app (op O) s) =
    (aStage(a,i)).hom.app (op O) ((limit.π topSystem(Z) i).hom.app (op O) s) at hmapS
  change red(Z',U(Z',pre(a,O),j),i) ((α(Z',pre(a,O))).hom ((aI(a)).hom.app (op O) s) j) =
    (β(Z',pre(a,O))).hom.app i
      ((limit.π topSystem(Z') i).hom.app (op pre(a,O)) ((aI(a)).hom.app (op O) s)) j at hprojJ
  change red(Z',U(Z',pre(a,O),j),i) ((α(Z',pre(a,O))).hom ((aI(a)).hom.app (op O) s) j) =
    red(Z',U(Z',pre(a,O),j),i) (bI(a,O,j) ((α(Z,O)).hom s j))
  rw [hprojJ, hmapS]
  exact hstage a O i s j

variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "componentMap" => harrisCoefficientComponentMap K p l
set_option hygiene false in
local notation "F(" Z ")" => cmHarrisCompletedBettiSheaf D C ρ p level(Z) l
set_option hygiene false in
local notation "componentIso(" Z "," O ")" => replicatedSheafSectionsIso
  (X := Xcl(Z)) (Y := B(Z)) (e(Z)) S F(Z) O
set_option hygiene false in
local notation "c(" Z "," O ")" => cmHarrisIntegralBettiToCompleted D C ρ p level(Z) l O
set_option hygiene false in
local notation "cPull(" a "," V ")" =>
  cmHarrisCompletedBettiLocalSectionsPullback D C ρ p smallArrow(a) V l
set_option hygiene false in
local notation "aS(" a ")" => cmHarrisTopologicalCompletedPushforwardMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u ρ p l smallArrow(a)
set_option hygiene false in
local notation "sI(" Z ")" => cmHarrisTopologicalIntegralToCompleted D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q level(Z) u ρ p existence geometry (hRigid level(Z)) l

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem completed_component_restrict {V V' : Opens B(Z)} (hV : V = V')
    (t : IL(Z,V)) :
    c(Z,V') (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p level(Z) (V : Set B(Z))
        hV.ge t) =
      (F(Z)).obj.map (eqToHom (congrArg op hV)) (c(Z,V) t) := by
  subst V'
  simp only [eqToHom_refl]
  rfl

/-- The finite-stage section transport implies the scalar comparison on the
integral limit. -/
theorem cmHarrisIntegralCoefficientScalarTransport_of_stageSections (hstage : stageStatement) :
    CMHarrisIntegralCoefficientScalarTransportStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ u existence geometry hRigid l := by
  intro X Y b
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext P
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let O := P.unop
  let sC := (sI(X)).hom.app (op O) s
  change (power(X,Y) • aS(b)).hom.app (op O) sC =
    (sI(Y)).hom.app (op pre(b,O)) ((aI(b)).hom.app (op O) s)
  apply (componentIso(Y,pre(b,O))).toLinearEquiv.injective
  funext j
  let V := U(X,O,j)
  let V' := U(Y,pre(b,O),j)
  let hV : preB(b,V) = V' :=
    productComponentOpen_preimage (X := Xcl(Y)) (Y := B(Y))
      (X' := Xcl(X)) (Y' := B(X)) (e(Y)) (e(X)) cop(b) O j
  let t := (α(X,O)).hom s j
  have hC (T : J) (Q : Opens Xcl(T)) (v : (Aint(T)).obj.obj (op Q)) (k : u.index) :
      (componentIso(T,Q)).hom ((sI(T)).hom.app (op Q) v) k =
        c(T,U(T,Q,k)) ((α(T,Q)).hom v k) :=
    cmHarrisTopologicalIntegralToCompleted_component D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q level(T) u ρ p existence geometry
      (hRigid level(T)) l Q v k
  have hp := replicatedSheafPushforwardMap_sections (X := Xcl(Y)) (Y := B(Y))
    (X' := Xcl(X)) (Y' := B(X)) (e(Y)) (e(X)) S cop(b)
    (cmHarrisCompletedBettiPushforwardMap D C ρ p l smallArrow(b)) O sC j
  change (componentIso(Y,pre(b,O))).hom ((aS(b)).hom.app (op O) sC) j =
    (F(Y)).obj.map (eqToHom (congrArg op hV))
      (cPull(b,V) ((componentIso(X,O)).hom sC j)) at hp
  change (componentIso(Y,pre(b,O))).hom
      (power(X,Y) • (aS(b)).hom.app (op O) sC) j =
    (componentIso(Y,pre(b,O))).hom
      ((sI(Y)).hom.app (op pre(b,O)) ((aI(b)).hom.app (op O) s)) j
  rw [map_nsmul]
  change power(X,Y) • (componentIso(Y,pre(b,O))).hom ((aS(b)).hom.app (op O) sC) j =
    (componentIso(Y,pre(b,O))).hom
      ((sI(Y)).hom.app (op pre(b,O)) ((aI(b)).hom.app (op O) s)) j
  rw [hp, hC X O s j, hC Y (pre(b,O)) _ j,
    cmHarrisScaledIntegralCoefficientPushforward_component D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ u existence geometry hRigid b hstage O s j]
  change power(X,Y) • (F(Y)).obj.map (eqToHom (congrArg op hV)) (cPull(b,V) (c(X,V) t)) =
    c(Y,V') (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p level(Y)
      (preB(b,V)).1 hV.ge (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p b.unop V t))
  let r := (F(Y)).obj.map (eqToHom (congrArg op hV))
  calc
    _ = r (power(X,Y) • cPull(b,V) (c(X,V) t)) :=
      (map_nsmul r.hom power(X,Y) (cPull(b,V) (c(X,V) t))).symm
    _ = r (c(Y,preB(b,V)) (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p b.unop V t)) :=
      congrArg (fun x => r x) (cmHarrisIntegralBettiToCompleted_pullback D C ρ p l b.unop V t).symm
    _ = _ :=
      (completed_component_restrict D C p ρ (Z := Y) l hV
        (cmHarrisIntegralBettiLocalSectionsPullback D C ρ p b.unop V t)).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
