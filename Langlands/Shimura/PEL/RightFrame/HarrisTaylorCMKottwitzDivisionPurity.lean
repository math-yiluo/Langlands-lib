import Langlands.AbelianScheme.AbelianReductionProof
import Langlands.AbelianScheme.PotentialSemistableReductionProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzPurityFromPotentialGoodReduction

/-! # Pointwise purity for Harris division algebra data -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open scoped Valued

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation Langlands.LocalGalois
open Langlands.Geometry Langlands.Shimura.Coefficients Langlands.Shimura.PEL.HarrisKottwitz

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
  (U : SmallCMLevel D)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "componentAt" v:max s:max => componentMap s
  (_root_.ConnectedComponents.mk
    (Classical.arbitrary (Spec (.of (AlgebraicClosure (FiniteCompletion F v))))))
local notation "componentBase" v:max s:max => componentCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (chosen U).base
  (componentAt v s)
local notation "admissible" v:max s:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry (componentBase v s).obj
local notation "inclusion" v:max s:max => cmHarrisComponentInclusion D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (chosen U).base
  (componentAt v s) (admissible v s)
local notation "pointAt" v:max s:max hs:max =>
  (HarrisGeometricPoint.identity (AlgebraicClosure (FiniteCompletion F v))).comp
    (cmHarrisPointComponentMap D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality s hs).hom.left

/-- Potential good reduction at finite framed points for the division case. -/
theorem cmHarrisFramedPointPotentialGoodReduction_of_division (hD : D.IsDivision) :
    CMHarrisFramedPointPotentialGoodReductionStatement D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry := by
  intro v s hs M _ _ _ t _
  let := auxiliaryStarRing D C
  let r := cmHarrisFramedRepresentative D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor chosen U (admissible v s) (pointAt v s hs) (inclusion v s)
  let B := r.1.1.actionObj.abelianScheme
  obtain ⟨_, hn, _⟩ := r.2.property.2
  have hdim : B.HasRelativeDimension (Module.finrank ℚ E * n ^ 2) := hn.1
  exact Langlands.Shimura.HarrisTaylor.divisionPotentialGoodReduction D
    potentialSemistableReduction abelianReduction hD ((baseChange t).obj B)
    ((rationalBaseChangeEnd t B).comp r.1.1.actionObj.action)
    (hasRelativeDimension_baseChange B _ hdim t)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- Pointwise purity on the smooth proper coefficient models for Harris division algebra data. -/
def CMHarrisCoefficientDivisionPointwisePurityStatement : Prop :=
  D.IsDivision →
    CMHarrisCoefficientPointwisePurityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U

/-- The framed potential good reduction comparison gives the closed-fibre weights. -/
theorem cmHarrisCoefficientDivisionPointwisePurity :
    CMHarrisCoefficientDivisionPointwisePurityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry ρ hRigid := by
  intro hD
  exact cmHarrisCoefficientPointwisePurity_of_localGoodReduction D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ existence geometry hRigid
    (cmHarrisFixedPointLocalGoodReduction_of_potentialGoodReduction D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U existence geometry
      (cmHarrisFramedPointPotentialGoodReduction_of_division D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q U existence geometry hD))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
