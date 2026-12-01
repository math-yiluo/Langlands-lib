import Langlands.Cohomology.HarrisCMCohomology.Statement
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective

/-!
# Geometric CM torsion coefficients are finite locally constant

Every stage of the original CM torsion coefficient system on the CM level
`X_U` is finite locally constant: it becomes constant, with a finite value, on
the surjective finite étale coefficient cover of that stage. Inverse image along
the projection `X̄_U → X_U` keeps this property. Since `X̄_U` is proper over the
algebraic closure `F̄`, finiteness of all its étale cohomology modules
(SGA 4 XIV, Corollaire 1.2, stated as `ProperEtaleFinitenessStatement`) gives
`HarrisCMCohomologyFiniteStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.HarrisCMCohomology

open NumberField _root_.Algebra Langlands.AbelianScheme Langlands.Shimura Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel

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
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- Every stage of the original CM torsion coefficient system on `X_U` is finite
locally constant. Its restriction to the slice over the coefficient cover of the
stage is identified with the restriction of the constant sheaf on the finite
coefficient module; the cover is surjective. -/
theorem cmHarrisCoefficientSystem_isFiniteLocallyConstant (k : ℕᵒᵖ) :
    IsFiniteLocallyConstantEtaleSheaf
      ((cmHarrisCoefficientSystem D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm existence geometry
        hRigid).obj k) :=
  have : Finite ((cmHarrisCoefficientDiagram D ρ p U m hm).obj.obj k) :=
    cmHarrisCoefficientDiagram_finite D ρ p U m hm k
  isFiniteLocallyConstantEtaleSheaf_of_overPullbackIso _
    (cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence
      geometry hRigid k).2.2.1 _
    (cmHarrisCoefficientSystemTrivialization D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k)

/-- Every stage of the geometric CM torsion coefficient system on `X̄_U` is finite
locally constant: it is the inverse image of a finite locally constant stage on
`X_U` along the projection `X̄_U → X_U`. -/
theorem cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant (k : ℕᵒᵖ) :
    IsFiniteLocallyConstantEtaleSheaf
      ((cmHarrisGeometricCoefficientSystem D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm existence geometry
        hRigid).obj k) :=
  (cmHarrisCoefficientSystem_isFiniteLocallyConstant D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence
    geometry hRigid k).inverseImage _

/-- Finiteness of the étale cohomology of the proper geometric level `X̄_U` over
`F̄` with finite locally constant coefficients gives finiteness of every
cohomology module of every geometric CM torsion coefficient stage. -/
theorem harrisCMCohomologyFinite_of_properEtaleFiniteness
    (hP : ProperEtaleFinitenessStatement
      ((cmGeometricOverTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q).obj U).hom
      (HarrisCoefficientIntegers K p)) :
    HarrisCMCohomologyFiniteStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid :=
  fun degree r => hP _
    (cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence
      geometry hRigid r) degree

end Langlands.Cohomology.HarrisCMCohomology
