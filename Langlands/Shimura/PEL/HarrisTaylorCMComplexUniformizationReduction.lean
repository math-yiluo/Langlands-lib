import Langlands.AlgebraicGeometry.PointTopology.HProjectivePointCompactness
import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointedClasses
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective
import Langlands.Shimura.Unitary.HarrisLevelHausdorff

/-! # Topological assembly of the Harris complex uniformization -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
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
  [Module.Finite ℚ A]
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

local notation "φ" => cmHarrisComplexEmbedding D C
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom ((φ).comp (algebraMap F (AlgebraicClosure F))))
local notation "classes" => cmFieldIdentityClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β compatibility h htor
local notation "geometric" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ
local notation "pointTopology" => cmHarrisSchemeComplexTopology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "pointMap" => cmHarrisSchemeComplexMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "pointedEquiv" => cmHarrisComplexPointedClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ
local notation "level" => cmHarrisInverseOppositeLevel D
local notation "sh" => cmHarrisComplexPoints D C

/-- A forward period comparison on the pointed classes, with the original
transporter actions and continuity for the scheme point topology. -/
structure CMHarrisPointedPeriodComparison where
  index : Type
  finite_index : Finite index
  nonempty_index : Nonempty index
  equiv (V : SmallCMLevel D) : (classes).obj V.obj ≃ index × sh V
  map_compatibility {V V' : SmallCMLevel D} (f : V ⟶ V') (x : (classes).obj V.obj) :
    equiv V' ((classes).map f.hom x) =
      Prod.map id (C.tower.map ((level).map f)) (equiv V x)
  continuous (V : SmallCMLevel D) :
    @Continuous (points V) (index × sh V) (pointTopology V)
      (@instTopologicalSpaceProd index (sh V) ⊥ _) (equiv V ∘ pointedEquiv V)

/-- Compactness of the geometric level and Hausdorffness of the arithmetic
level upgrade the forward period comparison to the required homeomorphisms. -/
def cmHarrisComplexUniformizationOfPointedComparison
    (P : CMHarrisPointedPeriodComparison D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q) :
    CMHarrisComplexUniformization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q := by
  letI : Algebra (AlgebraicClosure F) ℂ := (φ).toAlgebra
  letI : TopologicalSpace P.index := ⊥
  letI : DiscreteTopology P.index := ⟨rfl⟩
  let e (V : SmallCMLevel D) : (points V) ≃ P.index × sh V :=
    (pointedEquiv V).trans (P.equiv V)
  let eₜ (V : SmallCMLevel D) :
      @Homeomorph (points V) (P.index × sh V) (pointTopology V) inferInstance := by
    letI : T2Space (sh V) := C.t2Space_tower D ((level).obj V)
    exact hProjectivePointHomeomorph (AlgebraicClosure F) ℂ ((geometric).obj V)
      (cmGeometricOverTower_projective D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q V) (e V) (P.continuous V)
  refine ⟨φ, cmHarrisComplexEmbedding_comp D C, P.index, P.finite_index, P.nonempty_index,
    eₜ, ?_⟩
  intro V V' f p
  change P.equiv V' (pointedEquiv V' (pointMap f p)) =
    Prod.map id (C.tower.map ((level).map f)) (P.equiv V (pointedEquiv V p))
  rw [cmHarrisComplexPointedClassEquiv_map]
  exact P.map_compatibility f (pointedEquiv V p)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
