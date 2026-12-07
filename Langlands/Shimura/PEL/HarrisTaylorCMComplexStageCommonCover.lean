import Langlands.Shimura.PEL.HarrisTaylorCMComplexStageAssociatedTransport
import Langlands.Shimura.PEL.HarrisTaylorCMComplexTransportCoverLevels
import Langlands.Shimura.Coefficients.EtaleTransportCoverProjections

/-! # The common transport cover and its fine level -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram EtaleDerivedGlobalPullback
open Langlands.Global AdelicFunctoriality
open scoped CategoryTheory.Prod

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

set_option hygiene false in
local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
set_option hygiene false in
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "projection" => cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option hygiene false in
local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "system" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ existence geometry
  (hRigid U)
set_option hygiene false in
local notation "geometricSystem" U:max => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U)
set_option hygiene false in
local notation "transportMap" => cmHarrisTransportSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ
set_option hygiene false in
local notation "geometricGaloisSchemes" => cmScaledGeometricGaloisSchemes D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ
set_option hygiene false in
local notation "galoisCoefficients" => cmHarrisScaledGeometricGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

variable {X Y : CMScaledLevel D ρ p} (a : X ⟶ Y) (k : ℕᵒᵖ)

set_option hygiene false in
local notation "b" => CMScaledLevel.Hom.hom a
set_option hygiene false in
local notation "f0" => (schemes).map b
set_option hygiene false in
local notation "fG" => (geometricSchemes).map b
set_option hygiene false in
local notation "πG(" U ")" => (projection).app U
set_option hygiene false in
local notation "sqG" => ((projection).naturality b).symm
set_option hygiene false in
local notation "G(" U ")" => (cmHarrisCoefficientGroups D ρ p U ℓ hℓ).obj k
set_option hygiene false in
local notation "M(" U ")" => (cmHarrisCoefficientDiagram D ρ p U ℓ hℓ).action k
set_option hygiene false in
local notation "O(" U ")" => (cmHarrisCoefficientEtaleDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p ℓ hℓ existence geometry (hRigid U)).action k
set_option hygiene false in
local notation "T(" U ")" => (cmHarrisGeometricCoefficientEtaleDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p ℓ hℓ existence geometry (hRigid U)).action k
set_option hygiene false in
local notation "hO(" U ")" => cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U) k
set_option hygiene false in
local notation "hT(" U ")" => cmHarrisGeometricCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U) k
set_option hygiene false in
local notation "eT(" U ")" => cmHarrisGeometricCoefficientEtaleActionPullbackIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U) k
set_option hygiene false in
local notation "eG(" U ")" => (cmHarrisGeometricCoefficientSystemAssociatedIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U)).app k
set_option hygiene false in
local notation "I(" f ")" => inverseImage f Rcoeff
set_option hygiene false in
local notation "r(" f "," U ")" => (inverseImageIsoRestriction f Rcoeff).hom.app U
set_option hygiene false in
local notation "κ(" f "," Y "," V ")" => (inverseImageConstantAssociatedMap f Rcoeff Y).app V
set_option hygiene false in
local notation "t0" => cmHarrisStageTransportInverseImage D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k
set_option hygiene false in
local notation "tG" => cmHarrisGeometricStageTransport D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k
set_option hygiene false in
local notation "d0" => cmHarrisTransportDatum D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ a
  (le_refl k.unop) f0 rfl

set_option hygiene false in
local notation "dG" => cmHarrisGeometricStageTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k

variable (φ : AlgebraicClosure F →+* ℂ)

set_option hygiene false in
local notation "dC" => cmHarrisComplexStageTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ
set_option hygiene false in
local notation "cOver" => cmHarrisComplexOverTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ
set_option hygiene false in
local notation "πC(" U ")" => cmHarrisComplexProjectionToGeometric D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ U
set_option hygiene false in
local notation "fC" => ((cOver).map b).left
set_option hygiene false in
local notation "sqC" => (cmHarrisComplexProjection_map D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ b).symm
set_option hygiene false in
local notation "N" => cmScaledTransportLevel D p ρ a k.unop k.unop
set_option hygiene false in
local notation "N_le" => cmScaledTransportLevel_le D p ρ a k.unop k.unop
set_option hygiene false in
local notation "fine(" U ")" => cmHarrisCoefficientLevel D ρ p U ℓ hℓ k.unop
set_option hygiene false in
local notation "fine_le(" U ")" => cmHarrisCoefficientLevel_le D ρ p U ℓ hℓ k.unop
set_option hygiene false in
local notation "i(" U ")" => smallCMInclusion D fine_le(U)
set_option hygiene false in
local notation "nX" => smallCMInclusion D N_le
set_option hygiene false in
local notation "nFineX" => smallCMInclusion D (cmScaledTransportLevel_le_coeff D p ρ a k.unop k.unop)
set_option hygiene false in
local notation "nFineY" => smallCMTransporterRestrict D b N fine(Y.level)
  (cmScaledTransportLevel_conj D p ρ a k.unop k.unop)
set_option hygiene false in
local notation "gSq(" m ")" => cmGeometricSchemeTower_map_isPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q m
set_option hygiene false in
local notation "cSq(" m ")" => cmHarrisComplexLevelMap_isPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ m
set_option hygiene false in
local notation "oc" => Langlands.Cohomology.ArtinComparison.complexEtaleOver ((cOver).obj X.level)
set_option hygiene false in
local notation "gt" => (gSq(nX)).isoPullback
set_option hygiene false in
local notation "ct" => (cSq(nX)).isoPullback

private def geometricCoverInclusionIso : ((geometricSchemes).obj N) ≅ (dG).cover.V.left := gt

set_option hygiene false in
local notation "gi" => geometricCoverInclusionIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k

private def commonCoverPullbackMap :
    pullback ((geometricSchemes).map nX) πC(X.level) ⟶ (dC).cover.V.left :=
  pullback.map ((geometricSchemes).map nX) πC(X.level) (dG).cover.V.hom πC(X.level)
    (gi).hom (𝟙 _) (𝟙 _) (by
      rw [Category.comp_id]
      exact (gSq(nX)).isoPullback_hom_snd.symm) (by simp)

set_option hygiene false in
local notation "cMap" => commonCoverPullbackMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ

private instance commonCoverPullbackMap_isIso : IsIso cMap := by
  unfold commonCoverPullbackMap
  infer_instance

private theorem commonCoverPullbackMap_fst :
    cMap ≫ pullback.fst (dG).cover.V.hom πC(X.level) =
      pullback.fst ((geometricSchemes).map nX) πC(X.level) ≫ (gi).hom := by
  unfold commonCoverPullbackMap
  exact pullback.lift_fst _ _ _

private theorem commonCoverPullbackMap_snd :
    cMap ≫ pullback.snd (dG).cover.V.hom πC(X.level) =
      pullback.snd ((geometricSchemes).map nX) πC(X.level) := by
  unfold commonCoverPullbackMap
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

set_option hygiene false in
local notation "cMapFst" => commonCoverPullbackMap_fst D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ
set_option hygiene false in
local notation "cMapSnd" => commonCoverPullbackMap_snd D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ

private theorem commonCoverIso_snd :
    ((ct).hom ≫ cMap) ≫ pullback.snd (dG).cover.V.hom πC(X.level) = ((cOver).map nX).left := by
  rw [Category.assoc, cMapSnd]
  exact (cSq(nX)).isoPullback_hom_snd

/-- The actual complex common cover of the stage transport is the complex
level at the common fine subgroup. -/
def cmHarrisComplexStageCommonCoverIso : (cOver).obj N ≅ ((oc).obj (dC).cover.V).left :=
  Over.isoMk (ct ≪≫ asIso cMap) (by
    change ((ct).hom ≫ cMap) ≫ pullback.snd (dG).cover.V.hom πC(X.level) ≫
      ((cOver).obj X.level).hom = _
    have h0 := congrArg (· ≫ ((cOver).obj X.level).hom) (commonCoverIso_snd D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
      a k φ)
    simp only [Category.assoc] at h0 ⊢
    exact h0.trans (Over.w ((cOver).map nX)))

set_option hygiene false in
local notation "ci" => cmHarrisComplexStageCommonCoverIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ

/-- The common-cover identification respects the projection to its geometric cover. -/
@[reassoc]
theorem cmHarrisComplexStageCommonCoverIso_fst :
    (ci).hom.left ≫ pullback.fst (dG).cover.V.hom πC(X.level) = πC(N) ≫ (gi).hom := by
  change ((ct).hom ≫ cMap) ≫ pullback.fst (dG).cover.V.hom πC(X.level) = _
  rw [Category.assoc, cMapFst]
  exact (cSq(nX)).isoPullback_hom_fst_assoc _

/-- The common-cover identification respects the projection to the complex coarse level. -/
@[reassoc]
theorem cmHarrisComplexStageCommonCoverIso_snd :
    (ci).hom.left ≫ (dC).cover.V.hom = ((cOver).map nX).left :=
  commonCoverIso_snd D C preservation composition unitCoherence associativity comparison symmetry
    stability square universality dualityNaturality polarizationStability compatibility h htor q p ρ
    existence geometry hRigid a k φ

private theorem commonTarget_levelSquare : nFineX ≫ i(X.level) = nX :=
  smallCMInclusion_trans D _ _

private theorem commonSource_levelSquare : nFineY ≫ i(Y.level) = nX ≫ b := by
  apply ObjectProperty.hom_ext
  apply CompactOpenLevel.Arrow.ext
  change (b).hom.element * 1 = 1 * (b).hom.element
  simp

private theorem geometricCoverInclusionIso_target :
    (gi).hom ≫ (dG).toTarget.left = (geometricSchemes).map nFineX := by
  let e := (gSq(i(X.level))).isoPullback
  apply (cancel_mono e.hom).mp
  change ((gi).hom ≫ (((etaleObjectPullback πG(X.level)).map (d0).toTarget).left ≫ e.inv)) ≫ e.hom =
    (geometricSchemes).map nFineX ≫ e.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    erw [etaleObjectPullback_map_fst πG(X.level) (d0).toTarget,
      (gSq(nX)).isoPullback_hom_fst_assoc, (gSq(i(X.level))).isoPullback_hom_fst]
    exact ((projection).naturality nFineX).symm
  · simp only [Category.assoc]
    erw [etaleObjectPullback_map_snd πG(X.level) (d0).toTarget, (gSq(nX)).isoPullback_hom_snd,
      (gSq(i(X.level))).isoPullback_hom_snd, ← (geometricSchemes).map_comp,
      commonTarget_levelSquare D p ρ a k]

variable [Etale f0] [Etale fG]

omit [Etale fG] in
private theorem originalCommonCover_source :
    (d0).toSourcePost.left = (schemes).map nFineY := by
  change pullback.lift _ _ _ ≫ pullback.fst (O(Y.level)).V.hom f0 = _
  exact pullback.lift_fst _ _ _

private theorem geometricCoverInclusionIso_source :
    (gi).hom ≫ (dG).toSourcePost.left = (geometricSchemes).map nFineY := by
  let e := (gSq(i(Y.level))).isoPullback
  let t := (d0).baseChange sqG
  have ht : (dG).toSourcePost.left ≫ e.hom = t.toSourcePost.left :=
    EtaleTransportDatum.changeEndpointCovers_toSourcePost eT(Y.level) eT(X.level) t
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, ht]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    erw [EtaleTransportDatum.baseChange_toSourcePost_fst sqG (d0),
      (gSq(nX)).isoPullback_hom_fst_assoc, originalCommonCover_source D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ existence geometry hRigid a k,
      (gSq(i(Y.level))).isoPullback_hom_fst]
    exact ((projection).naturality nFineY).symm
  · have hw : t.toSourcePost.left ≫ pullback.snd (O(Y.level)).V.hom πG(Y.level) =
        (dG).cover.V.hom ≫ fG := MorphismProperty.Over.w t.toSourcePost
    simp only [Category.assoc]
    erw [hw, (gSq(nX)).isoPullback_hom_snd_assoc, (gSq(i(Y.level))).isoPullback_hom_snd,
      ← (geometricSchemes).map_comp, ← (geometricSchemes).map_comp,
      commonSource_levelSquare D p ρ a k]

set_option hygiene false in
local notation "ccIso(" U ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ U ρ p existence geometry (hRigid U) k
set_option hygiene false in
local notation "ccFst(" U ")" => cmHarrisComplexCoefficientCoverLevelIso_hom_fst D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry (hRigid U) k
set_option hygiene false in
local notation "ccSnd(" U ")" => cmHarrisComplexCoefficientCoverLevelIso_hom_snd D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry (hRigid U) k
set_option hygiene false in
local notation "ciFst" => cmHarrisComplexStageCommonCoverIso_fst D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ
set_option hygiene false in
local notation "ciSnd" => cmHarrisComplexStageCommonCoverIso_snd D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ

omit [Etale f0] [Etale fG] in
/-- The target map of the complex common cover is the inclusion from the
common fine level to the target coefficient level. -/
@[reassoc]
theorem cmHarrisComplexStageCommonCoverIso_toTarget :
    (ci).hom.left ≫ (dC).toTarget.left = ((cOver).map nFineX).left ≫ (ccIso(X.level)).hom.left := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    erw [EtaleTransportDatum.baseChange_toTarget_fst sqC (dG), reassoc_of% ciFst,
      geometricCoverInclusionIso_target D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q p ρ existence geometry hRigid a k,
      ccFst(X.level)]
    exact (cmHarrisComplexProjection_map D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ nFineX).symm
  · have hw := MorphismProperty.Over.w (dC).toTarget
    simp only [Category.assoc]
    erw [hw, ciSnd, ccSnd(X.level), ← Over.comp_left,
      ← Functor.map_comp, commonTarget_levelSquare D p ρ a k]

variable [Etale fC]

/-- The source map of the complex common cover is the restriction of the
original transporter to the common fine level. -/
@[reassoc]
theorem cmHarrisComplexStageCommonCoverIso_toSourcePost :
    (ci).hom.left ≫ (dC).toSourcePost.left = ((cOver).map nFineY).left ≫ (ccIso(Y.level)).hom.left := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    erw [EtaleTransportDatum.baseChange_toSourcePost_fst (f := fG) (g := fC) sqC (dG),
      reassoc_of% ciFst,
      geometricCoverInclusionIso_source D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q p ρ existence geometry hRigid a k,
      ccFst(Y.level)]
    exact (cmHarrisComplexProjection_map D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ nFineY).symm
  · have hw : (dC).toSourcePost.left ≫ pullback.snd (T(Y.level)).V.hom πC(Y.level) =
        (dC).cover.V.hom ≫ fC := MorphismProperty.Over.w (dC).toSourcePost
    simp only [Category.assoc]
    erw [hw, reassoc_of% ciSnd, ccSnd(Y.level), ← Over.comp_left,
      ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, commonSource_levelSquare D p ρ a k]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
