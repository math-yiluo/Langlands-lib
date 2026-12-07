import Langlands.Shimura.PEL.HarrisTaylorCMScaledStageAssociatedSection
import Langlands.Shimura.PEL.HarrisTaylorCMComplexStageCommonCover

/-! # Torsion stage transport of integral Betti sections -/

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

local instance instStageTransportIndexTopology : TopologicalSpace u.index := ⊥
local instance instStageTransportIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance instStageTransportIndexFinite : Finite u.index := u.finite_index
local instance instStageTransportDomainConnected : LocallyConnectedSpace C.Domain :=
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

set_option hygiene false in
local notation "aStage(" a "," i ")" => cmHarrisScaledTopologicalStagePushforward D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid a i

set_option hygiene false in
local notation "Xs(" Z ")" => (complexOver).obj level(Z)
set_option hygiene false in
local notation "fC(" a ")" => (complexOver).map smallArrow(a)
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "complexSystem(" Z ")" => cmHarrisComplexEtaleCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p existence geometry
  (hRigid level(Z))
set_option hygiene false in
local notation "Ccover(" Z "," i ")" => (cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p existence geometry
  (hRigid level(Z))).action i
set_option hygiene false in
local notation "hC(" Z "," i ")" => cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z)) i
set_option hygiene false in
local notation "Mc(" Z "," i ")" => (cmHarrisCoefficientDiagram D ρ p level(Z) ℓ hℓ).action i
set_option hygiene false in
local notation "eC(" Z "," i ")" => (cmHarrisComplexEtaleCoefficientSystemAssociatedIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z))).app i
set_option hygiene false in
local notation "eCh(" Z "," i ")" => (cmHarrisComplexEtaleCoefficientSystemAssociatedIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z))).hom.app i
set_option hygiene false in
local notation "AS(" Z "," i ")" => (etaleAssociatedFunctor (Xs(Z)).left Ccover(Z,i)).obj Mc(Z,i)
set_option hygiene false in
local notation "dC(" a "," i ")" => cmHarrisComplexStageTransportDatum D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  (a).unop i φ
set_option hygiene false in
local notation "rC(" a "," Z "," i ")" =>
  (Langlands.Geometry.EtaleInverseImage.inverseImageIsoRestriction (fC(a)).left R).hom.app AS(Z,i)
set_option hygiene false in
local notation "cEP(" a ")" => classicalEtalePullbackIso (fC(a)) R
set_option hygiene false in
local notation "cDiagram" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
set_option hygiene false in
local notation "Pb(" a ")" => TopCat.Sheaf.pullback (ModuleCat.{0} R) pointsMap(a)

private instance stageTransportLocallyOfFiniteType (Z : J) :
    LocallyOfFiniteType (Xs(Z)).hom :=
  inferInstanceAs (LocallyOfFiniteType ((complexOver).obj level(Z)).hom)

open TopCat.LocalHomeomorphOver

set_option hygiene false in
local notation "Gc(" Z "," i ")" => (cmHarrisCoefficientGroups D ρ p level(Z) ℓ hℓ).obj i
set_option hygiene false in
local notation "Ycl(" Z "," i ")" =>
  ((classicalSiteMap Xs(Z)).mapAction (Gc(Z,i))).obj Ccover(Z,i)
set_option hygiene false in
local notation "Wo(" Z "," O ")" => (opensInclusion Xcl(Z)).obj O
set_option hygiene false in
local notation "eP(" Z "," O "," i ")" => cmHarrisCoefficientOpenProductHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p
  existence geometry (hRigid level(Z)) u O i
set_option hygiene false in
local notation "lev(" Z "," i ")" => (cmHarrisCoefficientLevelProjection D ρ p level(Z) ℓ hℓ).app i
set_option hygiene false in
local notation "tr(" f ")" => (C.tower.map ((cmHarrisInverseOppositeLevel D).map f))
set_option hygiene false in
local notation "Uc(" Z "," O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) u O j


set_option hygiene false in
local notation "CP" => schemePointTopCatFunctor ℂ ℂ
set_option hygiene false in
local notation "levs(" Z ")" => cmHarrisCoefficientLevels D ρ p level(Z) ℓ hℓ
set_option hygiene false in
local notation "ccIso(" Z "," i ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z)) i
set_option hygiene false in
local notation "homeo(" Z "," i ")" => cmHarrisComplexCoefficientCoverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p existence geometry
  (hRigid level(Z)) u i
set_option hygiene false in
local notation "bH(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V
set_option hygiene false in
local notation "Nl(" a "," i ")" => cmScaledTransportLevel D p ρ (a).unop (i).unop (i).unop
set_option hygiene false in
local notation "nFineX(" a "," i ")" => smallCMInclusion D
  (cmScaledTransportLevel_le_coeff D p ρ (a).unop (i).unop (i).unop)
set_option hygiene false in
local notation "nFineY(" a "," i ")" => smallCMTransporterRestrict D smallArrow(a) Nl(a,i)
  (cmHarrisCoefficientLevel D ρ p level(Z) ℓ hℓ (i).unop)
  (cmScaledTransportLevel_conj D p ρ (a).unop (i).unop (i).unop)
set_option hygiene false in
local notation "ci(" a "," i ")" => cmHarrisComplexStageCommonCoverIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  (a).unop i φ
set_option hygiene false in
local notation "cpt(" a "," i ")" => TopCat.homeoOfIso ((CP).mapIso (ci(a,i)))

/-- The fine-level homeomorphism of the complex coefficient cover sends the image of a
point of the complex fine level to its uniformized coordinates. -/
theorem cmHarrisComplexCoefficientCoverHomeomorph_levelPoint (Z : J) (i : ℕᵒᵖ)
    (z : RingPoint ℂ ((complexOver).obj ((levs(Z)).obj i)) ℂ) :
    homeo(Z,i) (TopCat.homeoOfIso ((CP).mapIso (ccIso(Z,i))) z) = bH((levs(Z)).obj i) z := by
  change bH((levs(Z)).obj i) ((TopCat.homeoOfIso ((CP).mapIso (ccIso(Z,i)))).symm
    ((TopCat.homeoOfIso ((CP).mapIso (ccIso(Z,i)))) z)) = _
  rw [Homeomorph.symm_apply_apply]

variable (i : ℕᵒᵖ)

/-- In uniformized coordinates, the target map of the complex common cover of a stage
transport is the inclusion of the common fine level into the target coefficient level. -/
theorem cmHarrisComplexStageCommonCover_target_coordinates
    (w : RingPoint ℂ ((complexOver).obj Nl(a,i)) ℂ) :
    homeo(Z',i) (((classicalSiteMap Xs(Z')).map (dC(a,i)).toTarget).left (cpt(a,i) w)) =
      Prod.map id (tr(nFineX(a,i))) (bH(Nl(a,i)) w) := by
  have hpt : ((classicalSiteMap Xs(Z')).map (dC(a,i)).toTarget).left (cpt(a,i) w) =
      TopCat.homeoOfIso ((CP).mapIso (ccIso(Z',i))) (w ≫ (complexOver).map nFineX(a,i)) := by
    apply RingPoint.ext
    change (w.left ≫ (ci(a,i)).hom.left) ≫ (dC(a,i)).toTarget.left =
      (w.left ≫ ((complexOver).map nFineX(a,i)).left) ≫ (ccIso(Z',i)).hom.left
    rw [Category.assoc, Category.assoc, cmHarrisComplexStageCommonCoverIso_toTarget D C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
      geometry hRigid a.unop i φ]
  rw [hpt, cmHarrisComplexCoefficientCoverHomeomorph_levelPoint]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u nFineX(a,i) w

include existence geometry hRigid in
/-- In uniformized coordinates, the source map of the complex common cover of a stage
transport is the restricted transporter from the common fine level to the source
coefficient level. -/
theorem cmHarrisComplexStageCommonCover_source_coordinates [Etale (fC(a)).left]
    (w : RingPoint ℂ ((complexOver).obj Nl(a,i)) ℂ) :
    homeo(Z,i) ((CP).map (classicalTransportSourceOver (fC(a)) R (dC(a,i))) (cpt(a,i) w)) =
      Prod.map id (tr(nFineY(a,i))) (bH(Nl(a,i)) w) := by
  have : Etale ((cmSchemeTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q).map (CMScaledLevel.Hom.hom a.unop)) :=
    representedCMSchemeTower_map_etale_of_dominantCriterion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor
      (chosenCMLevelRepresentation D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q) existence geometry hRigid
      DominantUnramifiedEtaleProof.dominantUnramifiedEtale (CMScaledLevel.Hom.hom a.unop)
  have : Etale ((cmGeometricSchemeTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q).map (CMScaledLevel.Hom.hom a.unop)) :=
    cmGeometricSchemeTower_map_etale_of_dominantCriterion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
      DominantUnramifiedEtaleProof.dominantUnramifiedEtale (CMScaledLevel.Hom.hom a.unop)
  have hpt : (CP).map (classicalTransportSourceOver (fC(a)) R (dC(a,i))) (cpt(a,i) w) =
      TopCat.homeoOfIso ((CP).mapIso (ccIso(Z,i))) (w ≫ (complexOver).map nFineY(a,i)) := by
    apply RingPoint.ext
    change (w.left ≫ (ci(a,i)).hom.left) ≫ (dC(a,i)).toSourcePost.left =
      (w.left ≫ ((complexOver).map nFineY(a,i)).left) ≫ (ccIso(Z,i)).hom.left
    rw [Category.assoc, Category.assoc, cmHarrisComplexStageCommonCoverIso_toSourcePost D C
      preservation composition unitCoherence associativity comparison symmetry stability square
      universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
      geometry hRigid a.unop i φ]
  rw [hpt, cmHarrisComplexCoefficientCoverHomeomorph_levelPoint]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u nFineY(a,i) w

set_option hygiene false in
local notation "red(" Z "," O "," i ")" => cmHarrisBettiLatticeReduce D C ρ p level(Z)
  (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) O (i : ℕᵒᵖ).unop

private local instance stageTransportPointTopology (V : SmallCMLevel D) :
    TopologicalSpace (RingPoint ℂ ((complexOver).obj V) ℂ) :=
  schemePointTopology ℂ ((complexOver).obj V) ℂ

include existence geometry hRigid in
/-- On sections that come from the integral system, each torsion stage transporter agrees
with the reduction of the integral Betti transporter. -/
theorem cmHarrisStageSectionTransport :
    CMHarrisStageSectionTransportStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ u existence geometry hRigid := by
  intro Z Z' a O i s j
  have : Etale (fC(a)).left :=
    cmHarrisScaledComplexBase_etale D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ p ρ existence geometry hRigid a
  apply cmHarrisBettiCoefficientSections_ext D C ρ p level(Z') ℓ hℓ (U(Z',pre(a,O),j)) i.unop
  intro x
  have hmem : x.val ∈ cmHarrisComplexProjection D C level(Z') ⁻¹' (preB(a,U(Z,O,j))).1 :=
    (productComponentOpen_preimage (X := Xcl(Z')) (Y := B(Z')) (X' := Xcl(Z)) (Y' := B(Z))
      (e(Z')) (e(Z)) cop(a) O j).ge x.property
  let x' := cmHarrisBettiPreimageTransportLift D C smallArrow(a) (U(Z,O,j)) ⟨x.val, hmem⟩
  let w := (bH(Nl(a,i))).symm (j, cmHarrisComplexProjection D C Nl(a,i) x.val)
  let x0 := cmHarrisBettiCoefficientProjection D C ρ p level(Z) ℓ hℓ (U(Z,O,j)) i.unop x'
  let xQ := cmHarrisBettiCoefficientProjection D C ρ p level(Z') ℓ hℓ (U(Z',pre(a,O),j))
    i.unop x
  have hy : (prod.fst : (Ycl(Z',i)).V ⨯ Wo(Z',pre(a,O)) ⟶ _).left
        ((eP(Z',pre(a,O),i)).symm ⟨j, xQ⟩) =
      ((classicalSiteMap Xs(Z')).map (dC(a,i)).toTarget).left (cpt(a,i) w) := by
    apply (homeo(Z',i)).injective
    rw [cmHarrisComplexStageCommonCover_target_coordinates, ←
      cmHarrisCoefficientOpenProductHomeomorph_fst, Homeomorph.apply_symm_apply]
    dsimp only [w]
    rw [Homeomorph.apply_symm_apply, Prod.map_apply]
    exact Prod.ext rfl (cmHarrisComplexPointTower_inclusion_projection D C
      (cmScaledTransportLevel_le_coeff D p ρ a.unop i.unop i.unop) x.val).symm
  have hy' : (prod.fst : (Ycl(Z,i)).V ⨯ Wo(Z,O) ⟶ _).left ((eP(Z,O,i)).symm ⟨j, x0⟩) =
      (CP).map (classicalTransportSourceOver (fC(a)) R (dC(a,i))) (cpt(a,i) w) := by
    apply (homeo(Z,i)).injective
    rw [cmHarrisComplexStageCommonCover_source_coordinates, ←
      cmHarrisCoefficientOpenProductHomeomorph_fst, Homeomorph.apply_symm_apply]
    dsimp only [w]
    rw [Homeomorph.apply_symm_apply, Prod.map_apply]
    exact Prod.ext rfl (cmHarrisComplexProjection_transportLift D C nFineY(a,i) x.val)
  refine (cmHarrisScaledTopologicalStagePushforward_sectionValue D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry
    hRigid a i O ((limit.π topSystem(Z) i).hom.app (op O) s) j xQ j x0 (cpt(a,i) w)
    hy hy').trans ?_
  have hproj := cmHarrisTopologicalIntegralSectionsIso_proj D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p
    existence geometry (hRigid level(Z)) u O i
  have hprojJ := congrArg (fun r => r s j) hproj
  change red(Z,U(Z,O,j),i) ((α(Z,O)).hom s j) =
    (β(Z,O)).hom.app i ((limit.π topSystem(Z) i).hom.app (op O) s) j at hprojJ
  rw [← hprojJ]
  dsimp only [x0, xQ]
  rw [cmHarrisBettiLatticeReduce_apply, cmHarrisBettiLatticeReduce_apply]
  unfold cmHarrisIntegralBettiRelativeReduction
  change (cmHarrisTorsionTransport D ρ p a.unop (le_refl i.unop)).hom
      (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
  rw [cmHarrisTorsionTransport_mk]
  congr 1
  unfold cmHarrisIntegralBettiRelativeValue
  rw [LinearEquiv.eq_symm_apply]
  apply Subtype.ext
  refine (cmHarrisIntegralFrame_transport_coe D ρ p a.unop x.val.2 _).trans ?_
  erw [LinearEquiv.apply_symm_apply]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
