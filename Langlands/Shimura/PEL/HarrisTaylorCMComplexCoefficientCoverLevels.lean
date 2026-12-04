import Langlands.Shimura.PEL.HarrisTaylorCMComplexAssociatedSystem

/-! # The complex coefficient covers are the exact finer levels -/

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

variable (φ : AlgebraicClosure F →+* ℂ)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

set_option hygiene false in
local notation "complexProjection(" V ")" => cmHarrisComplexProjectionToGeometric
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor q φ V

/-- The projections from the complex levels to the geometric levels are natural in the level. -/
@[reassoc] theorem cmHarrisComplexProjection_map {U V : SmallCMLevel D} (f : U ⟶ V) :
    ((complexOver).map f).left ≫ complexProjection(V) =
      complexProjection(U) ≫ ((geometricOver).map f).left := by
  change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The complex level map is the base change of the geometric level map. -/
theorem cmHarrisComplexLevelMap_isPullback {U V : SmallCMLevel D} (f : U ⟶ V) :
    IsPullback complexProjection(U) ((complexOver).map f).left
      ((geometricOver).map f).left complexProjection(V) := by
  refine IsPullback.of_bot ?_ (cmHarrisComplexProjection_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ f).symm
    (cmHarrisComplexLevel_isPullback D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V).flip
  change IsPullback complexProjection(U) (((complexOver).map f).left ≫ ((complexOver).obj V).hom)
    (((geometricOver).map f).left ≫ ((geometricOver).obj V).hom) _
  simpa only [Over.w] using
    (cmHarrisComplexLevel_isPullback D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ U).flip

variable (U : SmallCMLevel D)

variable [Module.Finite ℚ A]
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
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "groups" => cmHarrisCoefficientGroups D ρ p U m hm
set_option hygiene false in
local notation "geometricCovers" => cmHarrisGeometricCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
set_option hygiene false in
local notation "complexCovers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid

set_option hygiene false in
local notation "levels" => cmHarrisCoefficientLevels D ρ p U m hm
set_option hygiene false in
local notation "fine(" i ")" => (levels).obj i
set_option hygiene false in
local notation "incl(" i ")" => smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ p U m hm (i).unop)
set_option hygiene false in
local notation "coverOver" => (complexCovers).obj ⋙
  ArtinComparison.complexEtaleOver ((complexOver).obj U) ⋙ Over.forget _
set_option hygiene false in
local notation "levelSquare(" i ")" => cmHarrisComplexLevelMap_isPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ incl(i)

/-- The actual complex coefficient cover is the complex level at the original coefficient kernel. -/
def cmHarrisComplexCoefficientCoverLevelIso (i : ℕᵒᵖ) :
    ((complexOver).obj (fine(i))) ≅ (coverOver).obj i :=
  Over.isoMk (levelSquare(i)).isoPullback (by
    change (levelSquare(i)).isoPullback.hom ≫
        pullback.snd ((geometricOver).map incl(i)).left complexProjection(U) ≫
        ((complexOver).obj U).hom = _
    rw [(levelSquare(i)).isoPullback_hom_snd_assoc, Over.w]
    rfl)

set_option hygiene false in
local notation "coverIso(" i ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid i

/-- The cover identification commutes with the maps to the coarse complex level. -/
@[reassoc (attr := simp)] theorem cmHarrisComplexCoefficientCoverLevelIso_hom_snd (i : ℕᵒᵖ) :
    (coverIso(i)).hom.left ≫ ((complexCovers).obj.obj i).hom =
      ((complexOver).map incl(i)).left :=
  (levelSquare(i)).isoPullback_hom_snd

/-- The cover identification commutes with the projection back to the geometric fine level. -/
@[reassoc (attr := simp)] theorem cmHarrisComplexCoefficientCoverLevelIso_hom_fst (i : ℕᵒᵖ) :
    (coverIso(i)).hom.left ≫
        pullback.fst ((geometricCovers).obj.obj i).hom complexProjection(U) =
      complexProjection(fine(i)) :=
  (levelSquare(i)).isoPullback_hom_fst

/-- The cover identification is natural in all coefficient level transitions. -/
def cmHarrisComplexCoefficientCoverLevelNatIso : (levels) ⋙ complexOver ≅ coverOver :=
  NatIso.ofComponents (fun i => coverIso(i)) (by
    intro i j f
    apply Over.OverMorphism.ext
    change ((complexOver).map ((levels).map f)).left ≫ (levelSquare(j)).isoPullback.hom =
      (levelSquare(i)).isoPullback.hom ≫ ((complexCovers).obj.map f).left
    have hf : ((complexCovers).obj.map f).left ≫
        pullback.fst ((geometricCovers).obj.obj j).hom complexProjection(U) =
      pullback.fst ((geometricCovers).obj.obj i).hom complexProjection(U) ≫
        ((geometricOver).map ((levels).map f)).left := pullback.lift_fst _ _ _
    have hs : ((complexCovers).obj.map f).left ≫
        pullback.snd ((geometricCovers).obj.obj j).hom complexProjection(U) =
      pullback.snd ((geometricCovers).obj.obj i).hom complexProjection(U) := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · erw [Category.assoc, (levelSquare(j)).isoPullback_hom_fst,
        Category.assoc, hf, ← Category.assoc, (levelSquare(i)).isoPullback_hom_fst]
      exact cmHarrisComplexProjection_map D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ ((levels).map f)
    · erw [Category.assoc, (levelSquare(j)).isoPullback_hom_snd,
        Category.assoc, hs, (levelSquare(i)).isoPullback_hom_snd]
      change (((complexOver).map ((levels).map f) ≫ ((complexOver).map incl(j))).left) =
        ((complexOver).map incl(i)).left
      rw [← CategoryTheory.Functor.map_comp]
      exact congrArg (fun k => ((complexOver).map k).left)
        (smallCMInclusion_trans D _ _))

set_option hygiene false in
local notation "normalArrow(" i "," g ")" => smallCMNormalInverseArrow D U (fine(i))
  (cmHarrisCoefficientLevel_le D ρ p U m hm (i).unop) g

private instance (i : ℕᵒᵖ) : ((fine(i)).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisCoefficientLevel_normal D ρ p U m hm i.unop

/-- The identification takes each residual action to the original inverse-right level map. -/
theorem cmHarrisComplexCoefficientCoverLevelIso_deck (i : ℕᵒᵖ) (g : U.obj.subgroup) :
    ((complexOver).map (normalArrow(i, g))).left ≫ (coverIso(i)).hom.left =
      (coverIso(i)).hom.left ≫ ((complexCovers).ρ i (QuotientGroup.mk g)).asHom.left := by
  let d := normalArrow(i, g)
  let gg := ((geometricCovers).ρ i (QuotientGroup.mk g)).asHom
  let gc := ((complexCovers).ρ i (QuotientGroup.mk g)).asHom
  have hg : gg.left = ((geometricOver).map d).left := rfl
  have hfst : gc.left ≫ pullback.fst ((geometricCovers).obj.obj i).hom complexProjection(U) =
      pullback.fst ((geometricCovers).obj.obj i).hom complexProjection(U) ≫ gg.left :=
    etaleTorsorPullbackFunctor_ρ_fst complexProjection(U) ((geometricCovers).action i)
      (QuotientGroup.mk g)
  have hcomm : ((complexOver).map d).left ≫ ((complexOver).map incl(i)).left =
      ((complexOver).map incl(i)).left := by
    apply pullback.hom_ext
    · change _ ≫ complexProjection(U) = _ ≫ complexProjection(U)
      erw [Category.assoc, cmHarrisComplexProjection_map D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ incl(i),
        ← Category.assoc, cmHarrisComplexProjection_map D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ d,
        Category.assoc, ← hg]
      exact congrArg (complexProjection(fine(i)) ≫ ·) (MorphismProperty.Over.w gg)
    · change (_ ≫ _) ≫ ((complexOver).obj U).hom = _ ≫ ((complexOver).obj U).hom
      let a := (complexOver).map d
      let b := (complexOver).map incl(i)
      exact (Category.assoc a.left b.left ((complexOver).obj U).hom).trans
        ((congrArg (a.left ≫ ·) (Over.w b)).trans ((Over.w a).trans (Over.w b).symm))
  have hsnd : gc.left ≫ pullback.snd ((geometricCovers).obj.obj i).hom complexProjection(U) =
      pullback.snd ((geometricCovers).obj.obj i).hom complexProjection(U) :=
    MorphismProperty.Over.w gc
  change ((complexOver).map d).left ≫ (levelSquare(i)).isoPullback.hom =
    (levelSquare(i)).isoPullback.hom ≫ gc.left
  apply pullback.hom_ext
  · erw [Category.assoc, (levelSquare(i)).isoPullback_hom_fst,
      Category.assoc, hfst, ← Category.assoc, (levelSquare(i)).isoPullback_hom_fst, hg]
    exact cmHarrisComplexProjection_map D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ d
  · erw [Category.assoc, (levelSquare(i)).isoPullback_hom_snd,
      Category.assoc, hsnd, (levelSquare(i)).isoPullback_hom_snd]
    exact hcomm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
