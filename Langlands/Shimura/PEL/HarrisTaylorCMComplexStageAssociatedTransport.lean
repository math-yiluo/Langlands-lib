import Langlands.Shimura.PEL.HarrisTaylorCMComplexStageTransport
import Langlands.Shimura.Coefficients.EtaleTransportCoverIso

/-! # The complex stage arrow in the associated coefficient sheaves -/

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

/-- The geometric transport datum based on the exact geometric coefficient covers. -/
def cmHarrisGeometricStageTransportDatum :
    EtaleTransportDatum (R := Rcoeff) fG T(Y.level) T(X.level) M(Y.level) M(X.level) :=
  ((d0).baseChange sqG).changeEndpointCovers (eT(Y.level)) (eT(X.level))

set_option hygiene false in
local notation "dG" => cmHarrisGeometricStageTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k

variable [Etale f0] [Etale fG]

/-- The geometric stage map transports the actual associated coefficients
using the geometric common cover and the original frame morphism. -/
@[reassoc]
theorem cmHarrisGeometricStageTransport_associated :
    tG ≫ (eG(X.level)).hom =
      (I(fG)).map (eG(Y.level)).hom ≫ r(fG,(etaleAssociatedFunctor _ T(Y.level)).obj M(Y.level)) ≫
        (dG).sheafMap hT(X.level) := by
  let e (U : SmallCMLevel D) := etaleAssociatedCoverIso Rcoeff M(U) eT(U)
  have he (U : SmallCMLevel D) : (eG(U)).hom = κ(πG(U),O(U),M(U)) ≫ (e U).hom := rfl
  rw [he X.level, he Y.level]
  change (squareInverseImageMap Rcoeff πG(Y.level) πG(X.level) f0 fG sqG _ ≫ (I(πG(X.level))).map t0) ≫
    κ(πG(X.level),O(X.level),M(X.level)) ≫ (e X.level).hom = _
  rw [Category.assoc]
  erw [EtaleTransportDatum.baseChange_sheafMap_assoc sqG (d0) hO(X.level)]
  erw [← EtaleTransportDatum.changeEndpointCovers_sheafMap ((d0).baseChange sqG)
    eT(Y.level) eT(X.level) ((hO(X.level)).pullback πG(X.level)) hT(X.level)]
  rw [Functor.map_comp, Category.assoc]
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
local notation "sqC" => (cmHarrisComplexProjection_map D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ b).symm
set_option hygiene false in
local notation "Ccover(" U ")" => (cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry
  (hRigid U)).action k
set_option hygiene false in
local notation "hC(" U ")" => cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence
  geometry (hRigid U) k
set_option hygiene false in
local notation "eC(" U ")" => (cmHarrisComplexEtaleCoefficientSystemAssociatedIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ U ρ p
  existence geometry (hRigid U)).app k
set_option hygiene false in
local notation "cDiagram" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ × ℕᵒᵖ
set_option hygiene false in
local notation "ah" => ((a.op, 𝟙 k) : ((op Y, k) : J) ⟶ ((op X, k) : J))

/-- The complex transport datum on the coefficient covers of the complex tower. -/
def cmHarrisComplexStageTransportDatum :
    EtaleTransportDatum (R := Rcoeff) fC Ccover(Y.level) Ccover(X.level) M(Y.level) M(X.level) :=
  (dG).baseChange sqC

set_option hygiene false in
local notation "dC" => cmHarrisComplexStageTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ

variable [Etale fC]

/-- The actual fixed-stage map of the complex diagram, in associated coefficient coordinates. -/
@[reassoc]
theorem cmHarrisScaledComplexCoefficientDiagram_fixedStage_associated :
    (cDiagram).map ah ≫ (eC(X.level)).hom =
      (I(fC)).map (eC(Y.level)).hom ≫
        r(fC,(etaleAssociatedFunctor _ Ccover(Y.level)).obj M(Y.level)) ≫
        (dC).sheafMap hC(X.level) := by
  have he (U : SmallCMLevel D) : (eC(U)).hom =
      (I(πC(U))).map (eG(U)).hom ≫ κ(πC(U),T(U),M(U)) := rfl
  rw [cmHarrisScaledComplexCoefficientDiagram_fixedStage_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid a k φ,
    he X.level, he Y.level]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, cmHarrisGeometricStageTransport_associated D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid a k]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  erw [← squareInverseImageMap_naturality_assoc Rcoeff πC(Y.level) πC(X.level) fG fC sqC
    (eG(Y.level)).hom, EtaleTransportDatum.baseChange_sheafMap (f := fG) (g := fC) sqC (dG) hT(X.level)]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
