import Langlands.Shimura.PEL.HarrisTaylorCMComplexCoefficientCoverLevels
import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointBaseChange

/-! # Uniformization of the actual complex coefficient covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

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
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p

open Langlands.AlgebraicGeometry.PointTopology

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "X" => (complexOver).obj U
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "covers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid
set_option hygiene false in
local notation "levels" => cmHarrisCoefficientLevels D ρ p U m hm
set_option hygiene false in
local notation "incl(" i ")" => (cmHarrisCoefficientLevelProjection D ρ p U m hm).app i
set_option hygiene false in
local notation "topCover(" i ")" => (ArtinComparison.classicalSiteMap X).obj ((covers).obj.obj i)
set_option hygiene false in
local notation "coverIso(" i ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid i
set_option hygiene false in
local notation "baseHomeo(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V
set_option hygiene false in
local notation "transport(" f ")" => (C.tower.map ((cmHarrisInverseOppositeLevel D).map f))

private def finePointIso (i : ℕᵒᵖ) :
    (schemePointTopCatFunctor ℂ ℂ).obj ((complexOver).obj ((levels).obj i)) ≅ (topCover(i)).left :=
  (schemePointTopCatFunctor ℂ ℂ).mapIso (coverIso(i))

/-- The actual topological coefficient cover is a disjoint union of the fine quotient spaces. -/
def cmHarrisComplexCoefficientCoverHomeomorph (i : ℕᵒᵖ) :
    @Homeomorph (topCover(i)).left (u.index × cmHarrisComplexPoints D C ((levels).obj i))
      (topCover(i)).left.str (@instTopologicalSpaceProd u.index (cmHarrisComplexPoints D C
        ((levels).obj i)) ⊥ _) := by
  letI : TopologicalSpace u.index := ⊥
  exact (TopCat.homeoOfIso (finePointIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i)).symm.trans
      (baseHomeo((levels).obj i))

set_option hygiene false in
local notation "homeo(" i ")" => cmHarrisComplexCoefficientCoverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i
set_option hygiene false in
local notation "finePoints(" i ")" => TopCat.homeoOfIso (finePointIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i)

private theorem cmHarrisComplexCoefficientCoverHomeomorph_finePoint (i : ℕᵒᵖ)
    (z : RingPoint ℂ ((complexOver).obj ((levels).obj i)) ℂ) :
    homeo(i) (finePoints(i) z) = baseHomeo((levels).obj i) z := by
  change baseHomeo((levels).obj i) ((finePoints(i)).symm (finePoints(i) z)) = _
  rw [Homeomorph.symm_apply_apply]

/-- The cover map agrees with the actual inclusion of coefficient levels under uniformization. -/
theorem cmHarrisComplexCoefficientCoverHomeomorph_projection (i : ℕᵒᵖ) (x : (topCover(i)).left) :
    baseHomeo(U) ((topCover(i)).hom x) = Prod.map id (transport(incl(i))) (homeo(i) x) := by
  obtain ⟨z, rfl⟩ := (finePoints(i)).surjective x
  rw [cmHarrisComplexCoefficientCoverHomeomorph_finePoint]
  have ez : (topCover(i)).hom (finePoints(i) z) = z ≫ (complexOver).map incl(i) := by
    apply RingPoint.ext
    change (z.left ≫ (coverIso(i)).hom.left) ≫ ((covers).obj.obj i).hom = _
    rw [Category.assoc, cmHarrisComplexCoefficientCoverLevelIso_hom_snd]
    rfl
  rw [ez]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u incl(i) z

/-- Every residual deck map agrees with the original inverse arrow under uniformization. -/
theorem cmHarrisComplexCoefficientCoverHomeomorph_deck (i : ℕᵒᵖ) (a : U.obj.subgroup)
    (x : (topCover(i)).left) :
    let d := smallCMNormalInverseArrow D U ((levels).obj i)
      (cmHarrisCoefficientLevel_le D ρ p U m hm i.unop) a
    homeo(i) (((ArtinComparison.classicalSiteMap X).map
      ((covers).ρ i (QuotientGroup.mk a)).asHom).left x) =
        Prod.map id (transport(d)) (homeo(i) x) := by
  let d := smallCMNormalInverseArrow D U ((levels).obj i)
    (cmHarrisCoefficientLevel_le D ρ p U m hm i.unop) a
  obtain ⟨z, rfl⟩ := (finePoints(i)).surjective x
  have ez : ((ArtinComparison.classicalSiteMap X).map
        ((covers).ρ i (QuotientGroup.mk a)).asHom).left (finePoints(i) z) =
      finePoints(i) (z ≫ (complexOver).map d) := by
    apply RingPoint.ext
    change (z.left ≫ (coverIso(i)).hom.left) ≫ ((covers).ρ i (QuotientGroup.mk a)).asHom.left =
      (z.left ≫ ((complexOver).map d).left) ≫ (coverIso(i)).hom.left
    rw [Category.assoc, Category.assoc, cmHarrisComplexCoefficientCoverLevelIso_deck]
  dsimp only
  rw [ez, cmHarrisComplexCoefficientCoverHomeomorph_finePoint,
    cmHarrisComplexCoefficientCoverHomeomorph_finePoint]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u d z

/-- The fine-level homeomorphisms respect the new cover maps as the coefficient
power varies. On each component these are the original level inclusions. -/
theorem cmHarrisComplexCoefficientCoverHomeomorph_map {i j : ℕᵒᵖ} (f : i ⟶ j)
    (x : (topCover(i)).left) :
    homeo(j) (((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)).left x) =
      Prod.map id (transport((levels).map f)) (homeo(i) x) := by
  obtain ⟨z, rfl⟩ := (finePoints(i)).surjective x
  let E := cmHarrisComplexCoefficientCoverLevelNatIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
    existence geometry hRigid
  have hE := congrArg (fun g => g.left) (E.hom.naturality f)
  change ((complexOver).map ((levels).map f)).left ≫ (coverIso(j)).hom.left =
    (coverIso(i)).hom.left ≫ ((covers).obj.map f).left at hE
  have ez : ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)).left (finePoints(i) z) =
      finePoints(j) (z ≫ (complexOver).map ((levels).map f)) := by
    apply RingPoint.ext
    change (z.left ≫ (coverIso(i)).hom.left) ≫ ((covers).obj.map f).left =
      (z.left ≫ ((complexOver).map ((levels).map f)).left) ≫ (coverIso(j)).hom.left
    simp only [Category.assoc, hE]
  rw [ez, cmHarrisComplexCoefficientCoverHomeomorph_finePoint,
    cmHarrisComplexCoefficientCoverHomeomorph_finePoint]
  exact CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u ((levels).map f) z

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
