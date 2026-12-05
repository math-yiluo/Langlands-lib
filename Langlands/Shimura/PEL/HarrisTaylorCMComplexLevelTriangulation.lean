import Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective
import Langlands.Shimura.PEL.HarrisTaylorCMComplexEtaleBaseChange
import Langlands.AlgebraicGeometry.PointTopology.ComplexProjectiveAlgebraicModel
import Langlands.Cohomology.ArtinComparison.ComplexEtaleSite
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs

/-! # Finite triangulations of the complex Harris levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology Langlands.Topology
open Langlands.Cohomology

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
  (φ : AlgebraicClosure F →+* ℂ) (U : SmallCMLevel D)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

/-- The complex base change of a geometric Harris level is H-projective over `Spec ℂ`. -/
theorem cmHarrisComplexLevel_isHProjective :
    Langlands.AlgebraicGeometry.IsHProjective ((complexOver).obj U).hom := by
  let _ : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  exact (cmGeometricOverTower_projective D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U).of_isPullback
      (IsPullback.of_hasPullback _ _)

/-- Given the compact real algebraic triangulation theorem, the space of complex points of
a complex Harris level admits a finite triangulation. -/
theorem cmHarrisComplexLevel_finiteTriangulation
    (htri : CompactRealAlgebraicTriangulationStatement) :
    Nonempty (FiniteTriangulation (ArtinComparison.complexPoints ((complexOver).obj U))) :=
  finiteTriangulation_complexProjectivePoints htri ((complexOver).obj U)
    (cmHarrisComplexLevel_isHProjective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ U)

/-- The space of complex points of a complex Harris level is Hausdorff. -/
theorem cmHarrisComplexLevel_t2Space :
    T2Space (ArtinComparison.complexPoints ((complexOver).obj U)) := by
  have : IsProper ((complexOver).obj U).hom :=
    (cmHarrisComplexLevel_isHProjective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ U).isProper
  exact t2Space_schemePointTopology ℂ ℂ ((complexOver).obj U)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
