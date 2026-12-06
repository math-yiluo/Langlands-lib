import Langlands.Shimura.PEL.HarrisTaylorCMScaledLambdaComparison
import Langlands.Shimura.PEL.HarrisTaylorCMScaledArtinComparison
import Langlands.Cohomology.ArtinComparison.EtaleStagePullback

/-! # Stage systems of the scaled complex coefficient diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleGeometricDiagram EtaleInverseImage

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
  (φ : AlgebraicClosure F →+* ℂ)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Global.FinitePlace ℚ)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "Galois" => Field.absoluteGaloisGroup F
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ × ℕᵒᵖ
set_option hygiene false in
local notation "atIdentity" => CategoryTheory.Prod.sectL (J) (SingleObj.star Galois)

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

set_option hygiene false in
local notation "complexProjection(" U ")" => cmHarrisComplexProjectionToGeometric
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor q φ U

set_option hygiene false in
local notation "galoisSchemes" => cmScaledGeometricGaloisSchemes D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ

set_option hygiene false in
local notation "scaledProjection" => cmHarrisScaledComplexProjection D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "galoisCoefficients" => cmHarrisScaledGeometricGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

set_option hygiene false in
local notation "complexCoefficients" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

set_option hygiene false in
local notation "geometricSystem(" U ")" => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p
  (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry (hRigid U)

set_option hygiene false in
local notation "complexSystem(" U ")" => cmHarrisComplexEtaleCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry (hRigid U)

set_option hygiene false in
local notation "complexBase" => (cmScaledLevelForget D p ρ ⋙ complexOver ⋙ Over.forget _).op
set_option hygiene false in
local notation "complexBaseOver" => (cmScaledLevelForget D p ρ ⋙ complexOver).op

set_option hygiene false in
local notation "topSystem(" U ")" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry (hRigid U)

set_option hygiene false in
local notation "sarrow(" Z "," κ ")" =>
  ((𝟙 (op Z), κ) : ((op Z, _) : J) ⟶ (op Z, _))

private theorem geometricStageArrow_id (Z : CMScaledLevel D ρ p) {k k' : ℕᵒᵖ} (κ : k ⟶ k') :
    (((atIdentity ⋙ galoisSchemes).map sarrow(Z, κ)).unop) =
      𝟙 ((geometricSchemes).obj Z.level) := by
  cases Z with
  | mk U s =>
    exact (cmScaledGeometricGaloisSchemes_map_sameLevel D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ U (s := s) (s' := s) (𝟙 _) κ
      (1 : Galois) (CategoryTheory.Functor.map_id _ _)).trans
      (cmGeometricGaloisMap_app_one D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U)

private theorem geometricStageArrow_map (Z : CMScaledLevel D ρ p) {k k' : ℕᵒᵖ} (κ : k ⟶ k') :
    ((galoisCoefficients).reindex atIdentity).map sarrow(Z, κ) =
      (inverseImageCongr R (geometricStageArrow_id D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ Z κ)).hom.app ((geometricSystem(Z.level)).obj k) ≫
        (inverseImageId R ((geometricSchemes).obj Z.level)).hom.app ((geometricSystem(Z.level)).obj k) ≫
        (geometricSystem(Z.level)).map κ := by
  cases Z with
  | mk U s =>
    have hmap := cmHarrisScaledGeometricGaloisCoefficientDiagram_map_sameLevel D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
      U (s := s) (s' := s) (𝟙 _) κ 1 1
      (fun hk φ' hφ hE e => by
        rw [one_smul]
        exact cmHarrisTransportSheafMap_id_le D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid p ρ
          ⟨U, s⟩ hk φ' hφ e)
      (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
    rw [one_smul, cmGeometricGaloisInverseImageIso_one] at hmap
    simp only [Category.assoc, inverseImageCongr_hom_app_trans_assoc] at hmap
    exact hmap

private theorem cmHarrisScaledComplexStageMap (Z : CMScaledLevel D ρ p) {k k' : ℕᵒᵖ}
    (κ : k ⟶ k') :
    (complexCoefficients).stageMap (B := complexBase) (op Z) κ =
      (complexSystem(Z.level)).map κ := by
  let e := diagramInverseImageId R complexBase (op Z)
  let M := (complexSystem(Z.level)).obj k
  let b := sarrow(Z, κ)
  let π := scaledProjection
  let p' := complexProjection(Z.level)
  let f := (((atIdentity ⋙ galoisSchemes).map b).unop)
  have hf : f = 𝟙 _ := geometricStageArrow_id D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ Z κ
  have hb : (complexCoefficients).map b =
      e.hom.app M ≫ (complexSystem(Z.level)).map κ := by
    change (CoefficientDiagram.pullback R π ((galoisCoefficients).reindex atIdentity)).map b = _
    rw [CoefficientDiagram.pullback_map, geometricStageArrow_map D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid Z κ]
    exact squareInverseImageMap_id_comp_map p' f ((complexBase).map (𝟙 (op Z))).unop
      (diagramProjection_square π b) hf (congrArg Quiver.Hom.unop ((complexBase).map_id (op Z)))
      ((geometricSystem(Z.level)).map κ)
  change e.inv.app M ≫ (complexCoefficients).map b = _
  rw [hb, Iso.inv_hom_id_app_assoc]

/-- At a fixed scaled level the complex étale stages are the coefficient
system at its underlying small level, with the original reduction maps. -/
def cmHarrisScaledComplexEtaleStageIso (Z : CMScaledLevel D ρ p) :
    (complexCoefficients).stageDiagram (B := complexBase) (op Z) ≅ complexSystem(Z.level) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' κ
    change (complexCoefficients).stageMap (B := complexBase) (op Z) (s := k) (t := k') κ ≫ 𝟙 _ =
      𝟙 _ ≫ (complexSystem(Z.level)).map κ
    rw [Category.comp_id, Category.id_comp]
    exact cmHarrisScaledComplexStageMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ p ρ existence geometry hRigid Z κ)

private instance complexBaseLocallyOfFiniteType (Z : (CMScaledLevel D ρ p)ᵒᵖ) :
    LocallyOfFiniteType (((complexBaseOver).obj Z).unop).hom :=
  inferInstanceAs (LocallyOfFiniteType ((complexOver).obj Z.unop.level).hom)

/-- The analytified stage sheaves at a fixed scaled level are the ordinary
torsion coefficient system at its underlying small level. -/
def cmHarrisScaledTopologicalStageIso (Z : (CMScaledLevel D ρ p)ᵒᵖ) :
    ArtinComparison.classicalStageSystem complexBaseOver complexCoefficients Z ≅
      topSystem(Z.unop.level) :=
  Functor.isoWhiskerRight (cmHarrisScaledComplexEtaleStageIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ p ρ existence geometry hRigid Z.unop)
    (ArtinComparison.inverseImage ((complexOver).obj Z.unop.level) R)

include existence geometry hRigid in
theorem cmHarrisScaledComplexBase_etale
    {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    Etale (((complexBaseOver).map a).unop.left) :=
  cmHarrisScaledComplexOverDiagram_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
    ((a, 𝟙 (op (0 : ℕ))) : ((X, op 0) : J) ⟶ (Y, op 0))

set_option hygiene false in
local notation "ordinaryPullback(" a ")" => TopCat.Sheaf.pullback (ModuleCat.{0} R)
  ((schemePointTopCatFunctor ℂ ℂ).map ((complexBaseOver).map a).unop)

/-- The actual topological stage systems carry pullback coefficient morphisms
for every scaled transporter. -/
def cmHarrisScaledTopologicalStagePullback
    {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    topSystem(X.unop.level) ⋙ ordinaryPullback(a) ⟶ topSystem(Y.unop.level) := by
  let e (Z : (CMScaledLevel D ρ p)ᵒᵖ) := cmHarrisScaledTopologicalStageIso D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid Z
  let ha := cmHarrisScaledComplexBase_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ p ρ existence geometry hRigid a
  exact Functor.whiskerRight (e X).inv (ordinaryPullback(a)) ≫
    ArtinComparison.classicalStagePullback complexBaseOver complexCoefficients a ha ≫ (e Y).hom

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
