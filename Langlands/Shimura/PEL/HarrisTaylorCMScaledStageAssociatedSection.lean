import Langlands.Shimura.PEL.HarrisTaylorCMIntegralTransportFromStages
import Langlands.Shimura.PEL.HarrisTaylorCMComplexStageAssociatedTransport
import Langlands.Topology.OrdinaryPullbackStalk
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalSectionValue
import Langlands.Cohomology.ArtinComparison.ClassicalEtalePullbackAssociatedValue

/-! # The scaled stage pushforward in associated coefficient coordinates -/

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

local instance instScaledStageIndexTopology : TopologicalSpace u.index := ⊥
local instance instScaledStageIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance instScaledStageIndexFinite : Finite u.index := u.finite_index
local instance instScaledStageDomainConnected : LocallyConnectedSpace C.Domain :=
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

private instance scaledStageLocallyOfFiniteType (Z : J) :
    LocallyOfFiniteType (Xs(Z)).hom :=
  inferInstanceAs (LocallyOfFiniteType ((complexOver).obj level(Z)).hom)

variable (i : ℕᵒᵖ)

include existence geometry hRigid in
/-- The ordinary pullback stage map at one torsion stage, in the coordinates of the
associated coefficient sheaves: it is the canonical comparison of the ordinary
pullback of an analytified étale sheaf with the analytified étale inverse image,
followed by the analytified coefficient map of the complex transport datum. -/
theorem cmHarrisScaledTopologicalStagePullback_associated [Etale (fC(a)).left] :
    (stage(a)).app i ≫ (inverseImage Xs(Z') R).map (eC(Z',i)).hom =
      (Pb(a)).map ((inverseImage Xs(Z) R).map (eC(Z,i)).hom) ≫
        (cEP(a)).hom.app AS(Z,i) ≫
        (inverseImage Xs(Z') R).map (rC(a,Z,i) ≫ (dC(a,i)).sheafMap hC(Z',i)) := by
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
  let F := (complexSystem(Z)).obj i
  have h1 : (stage(a)).app i =
      (Pb(a)).map ((inverseImage Xs(Z) R).map (𝟙 F)) ≫
        (𝟙 _ ≫ (cEP(a)).hom.app F ≫ 𝟙 _ ≫ (inverseImage Xs(Z') R).map
          ((cDiagram).map ((a.unop.op, 𝟙 i) : ((op Z.unop, i) : J × ℕᵒᵖ) ⟶ (op Z'.unop, i)))) ≫
        (inverseImage Xs(Z') R).map (𝟙 ((complexSystem(Z')).obj i)) := rfl
  have hid1 : (inverseImage Xs(Z) R).map (𝟙 F) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have hid2 : (inverseImage Xs(Z') R).map (𝟙 ((complexSystem(Z')).obj i)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have hid3 : (Pb(a)).map ((inverseImage Xs(Z) R).map (𝟙 F)) = 𝟙 _ :=
    (congrArg (Pb(a)).map hid1).trans (CategoryTheory.Functor.map_id _ _)
  have hst : (stage(a)).app i = (cEP(a)).hom.app F ≫ (inverseImage Xs(Z') R).map
      ((cDiagram).map ((a.unop.op, 𝟙 i) : ((op Z.unop, i) : J × ℕᵒᵖ) ⟶ (op Z'.unop, i))) := by
    rw [h1, hid3, hid2]
    simp only [Category.id_comp, Category.assoc]
    erw [Category.comp_id]
  have hnat := (cEP(a)).hom.naturality (eC(Z,i)).hom
  rw [hst, Category.assoc, ← Functor.map_comp, cmHarrisScaledComplexCoefficientDiagram_fixedStage_associated D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
    geometry hRigid a.unop i φ, Functor.map_comp]
  exact ((reassoc_of% hnat) _).symm

include existence geometry hRigid in
/-- The direct-image form of the stage map, evaluated on a section and read in the
associated coefficient sheaves, is the analytified coefficient map of the complex
transport datum applied to the ordinary pullback of the corresponding associated
section. -/
theorem cmHarrisScaledTopologicalStagePushforward_associated [Etale (fC(a)).left]
    (O : Opens Xcl(Z)) (t : ((topSystem(Z)).obj i).obj.obj (op O)) :
    ((inverseImage Xs(Z') R).map eCh(Z',i)).hom.app (op pre(a,O))
        ((aStage(a,i)).hom.app (op O) t) =
      ((inverseImage Xs(Z') R).map (rC(a,Z,i) ≫ (dC(a,i)).sheafMap hC(Z',i))).hom.app
        (op pre(a,O))
        (((cEP(a)).hom.app AS(Z,i)).hom.app (op pre(a,O))
          (TopCat.Sheaf.pullbackOpenSection pointsMap(a) ((inverseImage Xs(Z) R).obj AS(Z,i)) O
            (((inverseImage Xs(Z) R).map eCh(Z,i)).hom.app (op O) t))) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) pointsMap(a)
  have hA : aStage(a,i) = adj.unit.app _ ≫ (dir(a)).map ((stage(a)).app i) :=
    Adjunction.homEquiv_unit _ _ _ _
  have hu := adj.unit.naturality ((inverseImage Xs(Z) R).map (eC(Z,i)).hom)
  have key : aStage(a,i) ≫ (dir(a)).map ((inverseImage Xs(Z') R).map (eC(Z',i)).hom) =
      (inverseImage Xs(Z) R).map (eC(Z,i)).hom ≫ adj.unit.app _ ≫
        (dir(a)).map ((cEP(a)).hom.app AS(Z,i) ≫
          (inverseImage Xs(Z') R).map (rC(a,Z,i) ≫ (dC(a,i)).sheafMap hC(Z',i))) := by
    rw [hA, Category.assoc, ← Functor.map_comp, cmHarrisScaledTopologicalStagePullback_associated
      D C preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor q p ρ u
      existence geometry hRigid a i, Functor.map_comp]
    exact ((reassoc_of% hu) _).symm
  have hk := congrArg (fun ψ => ψ.hom.app (op O) t) key
  rw [TopCat.Sheaf.pullbackOpenSection_eq_unit]
  exact hk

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

include existence geometry hRigid in
/-- Pointwise form of the stage pushforward on the finite Betti sections: at a point
`x` of the `j`-th Betti copy over the preimage open, the transported section takes
the value of the coefficient morphism of the complex transport datum at the value of
the original section at a point `x0` of the `j0`-th copy, whenever both points come
from one point `xc` of the common cover of the transport datum. -/
theorem cmHarrisScaledTopologicalStagePushforward_sectionValue [Etale (fC(a)).left]
    (O : Opens Xcl(Z)) (t : ((topSystem(Z)).obj i).obj.obj (op O)) (j : u.index)
    (x : tr(lev(Z',i)) ⁻¹' (Uc(Z',pre(a,O),j) : Set B(Z'))) (j0 : u.index)
    (x0 : tr(lev(Z,i)) ⁻¹' (Uc(Z,O,j0) : Set B(Z)))
    (xc : ((classicalSiteMap Xs(Z')).obj (dC(a,i)).cover.V).left)
    (hy : (prod.fst : (Ycl(Z',i)).V ⨯ Wo(Z',pre(a,O)) ⟶ _).left
        ((eP(Z',pre(a,O),i)).symm ⟨j, x⟩) =
      ((classicalSiteMap Xs(Z')).map (dC(a,i)).toTarget).left xc)
    (hy' : (prod.fst : (Ycl(Z,i)).V ⨯ Wo(Z,O) ⟶ _).left ((eP(Z,O,i)).symm ⟨j0, x0⟩) =
      (schemePointTopCatFunctor ℂ ℂ).map (classicalTransportSourceOver (fC(a)) R (dC(a,i))) xc) :
    (((β(Z',pre(a,O))).hom.app i ((aStage(a,i)).hom.app (op O) t)) j).val x =
      (dC(a,i)).coefficient ((((β(Z,O)).hom.app i t) j0).val x0) := by
  rw [cmHarrisTopologicalCoefficientSectionProductIso_hom_apply D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q level(Z') ρ p existence
      geometry (hRigid level(Z')) u (pre(a,O)) i _ j x,
    cmHarrisTopologicalCoefficientSectionProductIso_hom_apply D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q level(Z) ρ p existence
      geometry (hRigid level(Z)) u O i t j0 x0,
    cmHarrisScaledTopologicalStagePushforward_associated D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry
      hRigid a i O t]
  exact classicalEtalePullback_associated_value (fC(a)) R hC(Z,i) hC(Z',i) (dC(a,i)) O
    (((inverseImage Xs(Z) R).map eCh(Z,i)).hom.app (op O) t) xc _ _ hy hy'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
