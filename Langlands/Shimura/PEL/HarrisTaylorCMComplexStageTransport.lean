import Langlands.Shimura.PEL.HarrisTaylorCMScaledComplexStages
import Langlands.Shimura.PEL.HarrisTaylorCMComplexCoefficientCoverLevels
import Langlands.Shimura.Coefficients.EtaleTransportBaseChange

/-! # The complex stage arrow as base change of Harris transport -/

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
local notation "atOne" => cmScaledGaloisArrow D p ρ a (𝟙 k) (1 : Galois)
set_option hygiene false in
local notation "f1" => ((geometricGaloisSchemes).map atOne).unop
set_option hygiene false in
local notation "M0" => ((system Y.level).obj k)
set_option hygiene false in
local notation "MG" => ((geometricSystem Y.level).obj k)

variable [Etale f0]

/-- The coefficient map at a fixed torsion stage, with source expressed
using geometric inverse image. -/
def cmHarrisStageTransportInverseImage : (inverseImage f0 Rcoeff).obj M0 ⟶
    (system X.level).obj k :=
  (inverseImageIsoRestriction f0 Rcoeff).hom.app M0 ≫
    transportMap a (le_refl k.unop) f0 rfl

set_option hygiene false in
local notation "t0" => cmHarrisStageTransportInverseImage D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k

/-- The geometric stage transport is obtained by pulling the original map
across the projection square of the scheme tower. -/
def cmHarrisGeometricStageTransport : (inverseImage fG Rcoeff).obj MG ⟶
    (geometricSystem X.level).obj k :=
  squareInverseImageMap Rcoeff πG(Y.level) πG(X.level) f0 fG ((projection).naturality b).symm M0 ≫
    (inverseImage πG(X.level) Rcoeff).map t0

set_option hygiene false in
local notation "tG" => cmHarrisGeometricStageTransport D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k

omit [Etale f0] in
private theorem cmHarrisGeometricStageTransport_base : f1 = fG := by
  change (galoisMap (1 : Galois)).app X.level ≫ fG = fG
  rw [cmGeometricGaloisMap_app_one D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q X.level, Category.id_comp]

set_option hygiene false in
local notation "hG" => cmHarrisGeometricStageTransport_base D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ a k

private theorem squareInverseImageMap_congr_top {S₁ S₂ T₁ T₂ : Scheme.{0}}
    (p₁ : T₁ ⟶ S₁) (p₂ : T₂ ⟶ S₂) (f : S₂ ⟶ S₁) {g g' : T₂ ⟶ T₁}
    (e : g = g') (s : p₂ ≫ f = g ≫ p₁) (s' : p₂ ≫ f = g' ≫ p₁)
    (M : EtaleDerivedSections.ModuleSheaf S₁ Rcoeff) :
    squareInverseImageMap Rcoeff p₁ p₂ f g s M =
      (inverseImageCongr Rcoeff e).hom.app ((inverseImage p₁ Rcoeff).obj M) ≫
        squareInverseImageMap Rcoeff p₁ p₂ f g' s' M := by
  subst g'
  simp [inverseImageCongr_refl]

/-- At the identity Galois arrow the actual stage map is geometric
transport along the original level arrow. -/
theorem cmHarrisScaledGeometricGaloisCoefficientDiagram_fixedStage_one :
    (galoisCoefficients).map atOne = (inverseImageCongr Rcoeff hG).hom.app MG ≫ tG := by
  rw [cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid atOne
    (hE := (inferInstance : Etale f0))]
  change squareInverseImageMap Rcoeff πG(Y.level) πG(X.level) f0 f1 _ M0 ≫
    (inverseImage πG(X.level) Rcoeff).map t0 = _
  rw [squareInverseImageMap_congr_top p πG(Y.level) πG(X.level) f0 hG _
      ((projection).naturality b).symm M0, Category.assoc]
  rfl

variable (φ : AlgebraicClosure F →+* ℂ)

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
local notation "cDiagram" => cmHarrisScaledComplexCoefficientDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ × ℕᵒᵖ
set_option hygiene false in
local notation "ah" => ((a.op, 𝟙 k) : ((op Y, k) : J) ⟶ ((op X, k) : J))
set_option hygiene false in
local notation "sqC" => (cmHarrisComplexProjection_map D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ b).symm

private theorem squareInverseImageMap_congr_base {S₁ S₂ T₁ T₂ : Scheme.{0}}
    (p₁ : T₁ ⟶ S₁) (p₂ : T₂ ⟶ S₂) {f f' : S₂ ⟶ S₁} (g : T₂ ⟶ T₁)
    (e : f = f') (s : p₂ ≫ f = g ≫ p₁) (s' : p₂ ≫ f' = g ≫ p₁)
    (M : EtaleDerivedSections.ModuleSheaf S₁ Rcoeff) :
    squareInverseImageMap Rcoeff p₁ p₂ f g s M ≫
      (inverseImage p₂ Rcoeff).map ((inverseImageCongr Rcoeff e).hom.app M) =
      squareInverseImageMap Rcoeff p₁ p₂ f' g s' M := by
  subst f'
  simp [inverseImageCongr_refl]

/-- At a fixed stage the complex diagram arrow is the base change of
geometric coefficient transport along the original level arrow. -/
theorem cmHarrisScaledComplexCoefficientDiagram_fixedStage_map :
    (cDiagram).map ah =
      squareInverseImageMap Rcoeff πC(Y.level) πC(X.level) fG fC sqC MG ≫
        (inverseImage πC(X.level) Rcoeff).map tG := by
  unfold cmHarrisScaledComplexCoefficientDiagram
  rw [CoefficientDiagram.pullback_map]
  change squareInverseImageMap Rcoeff πC(Y.level) πC(X.level) f1 fC _ MG ≫
    (inverseImage πC(X.level) Rcoeff).map ((galoisCoefficients).map atOne) = _
  rw [cmHarrisScaledGeometricGaloisCoefficientDiagram_fixedStage_one D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid a k]
  rw [Functor.map_comp, ← Category.assoc,
    squareInverseImageMap_congr_base p πC(Y.level) πC(X.level) fC hG _ sqC MG]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
