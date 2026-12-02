import Langlands.Shimura.PEL.HarrisTaylorCMComplexEtaleBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.AlgebraicGeometry.PointTopology.SchemeBaseChangeTopologyProofs

/-! # Base change and uniformization of the Harris CM complex point spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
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
local notation "geometricPoint(" V ")" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ V

set_option hygiene false in
local notation "geometricPointTopology(" V ")" => cmHarrisSchemeComplexTopology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ V

set_option hygiene false in
local notation "complexPoint(" V ")" => RingPoint ℂ ((complexOver).obj V) ℂ

set_option hygiene false in
local notation "complexPointTopology(" V ")" => schemePointTopology ℂ ((complexOver).obj V) ℂ

/-- The canonical point homeomorphism from relative `F̄`-points with values in `ℂ`
to the points of the complex base change. -/
def cmHarrisComplexPointBaseChangeHomeomorph (U : SmallCMLevel D) :
    @Homeomorph geometricPoint(U) complexPoint(U) geometricPointTopology(U) complexPointTopology(U) := by
  letI : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  letI : TopologicalSpace geometricPoint(U) := geometricPointTopology(U)
  letI : TopologicalSpace complexPoint(U) := complexPointTopology(U)
  exact Equiv.toHomeomorphOfContinuousOpen
    (ringPointBaseChangeEquiv (AlgebraicClosure F) ℂ ℂ ((geometricOver).obj U))
    (continuous_schemePointBaseChangeEquiv (AlgebraicClosure F) ℂ ℂ ((geometricOver).obj U))
    (isOpenMap_schemePointBaseChangeEquiv (AlgebraicClosure F) ℂ ℂ ((geometricOver).obj U))

set_option hygiene false in
local notation "pointBaseChange(" V ")" => cmHarrisComplexPointBaseChangeHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q φ V

/-- The homeomorphism of complex points respects each level map. -/
theorem cmHarrisComplexPointBaseChangeHomeomorph_naturality {U V : SmallCMLevel D}
    (f : U ⟶ V) (x : geometricPoint(U)) :
    pointBaseChange(V) (cmHarrisSchemeComplexMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ f x) =
        pointBaseChange(U) x ≫ (complexOver).map f := by
  let : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  exact ringPointBaseChangeEquiv_natural (AlgebraicClosure F) ℂ ℂ ((geometricOver).map f) x

variable [Module.Finite ℚ A]

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "baseChangeAtEmbedding(" V ")" => cmHarrisComplexPointBaseChangeHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u.embedding V

set_option hygiene false in
local notation "complexSchemeAtEmbedding" => cmHarrisComplexOverTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding

/-- The uniformization transferred to the complex points of the complex base-changed level. -/
def CMHarrisComplexUniformization.baseChangedHomeomorph (U : SmallCMLevel D) :
    @Homeomorph (RingPoint ℂ ((complexSchemeAtEmbedding).obj U) ℂ)
      (u.index × cmHarrisComplexPoints D C U)
      (schemePointTopology ℂ ((complexSchemeAtEmbedding).obj U) ℂ)
      (@instTopologicalSpaceProd u.index (cmHarrisComplexPoints D C U) ⊥ _) := by
  letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q u.embedding U
  letI := schemePointTopology ℂ ((complexSchemeAtEmbedding).obj U) ℂ
  letI : TopologicalSpace u.index := ⊥
  exact baseChangeAtEmbedding(U).symm.trans (u.homeomorph U)

set_option hygiene false in
local notation "uniformized(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph
  D C preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V

/-- The base-changed uniformization respects all level maps. -/
theorem CMHarrisComplexUniformization.baseChangedHomeomorph_map {U V : SmallCMLevel D}
    (f : U ⟶ V) (x : RingPoint ℂ ((complexSchemeAtEmbedding).obj U) ℂ) :
    uniformized(V) (x ≫ (complexSchemeAtEmbedding).map f) =
      Prod.map id (C.tower.map ((cmHarrisInverseOppositeLevel D).map f))
        (uniformized(U) x) := by
  let := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q u.embedding U
  let := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q u.embedding V
  let := schemePointTopology ℂ ((complexSchemeAtEmbedding).obj U) ℂ
  let := schemePointTopology ℂ ((complexSchemeAtEmbedding).obj V) ℂ
  let y := baseChangeAtEmbedding(U).symm x
  let g := cmHarrisSchemeComplexMap D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u.embedding f
  have hy : baseChangeAtEmbedding(V) (g y) = x ≫ (complexSchemeAtEmbedding).map f := by
    have hnat := cmHarrisComplexPointBaseChangeHomeomorph_naturality D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q u.embedding f y
    exact hnat.trans (congrArg (fun z => z ≫ (complexSchemeAtEmbedding).map f)
      (baseChangeAtEmbedding(U).apply_symm_apply x))
  change u.homeomorph V (baseChangeAtEmbedding(V).symm (x ≫ (complexSchemeAtEmbedding).map f)) =
    Prod.map id (C.tower.map ((cmHarrisInverseOppositeLevel D).map f)) (u.homeomorph U y)
  rw [← hy, Homeomorph.symm_apply_apply]
  exact u.homeomorph_map f y

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
