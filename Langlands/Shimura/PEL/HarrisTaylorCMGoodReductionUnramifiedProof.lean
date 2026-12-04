import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedReduction
import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModelsModel
import Langlands.Cohomology.EtaleSmoothProperInertia.Proof

/-! # Good-reduction unramifiedness of the λ-adic cohomology of a Harris CM level

The theorem `cmHarrisKottwitzGoodReductionUnramified` proves
`CMHarrisKottwitzGoodReductionUnramifiedStatement`: outside a finite set of rational places,
inertia at every place `v` of `F` acts trivially on `H^i(S_U ×_F F̄, W)_λ` for every
coefficient place `λ` of residue characteristic different from that of `v`. It applies the
reduction `cmHarrisKottwitzGoodReductionUnramified_of_models` to the smooth proper models of
`cmHarrisGoodReductionModels` and the inertia theorem `smoothProperModelInertia`. See
`HarrisTaylorCMGoodReductionUnramifiedProof.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation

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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- **Good-reduction unramifiedness of a Harris CM level.** There is a finite set `S₀` of
rational places such that for every place `v` of `F` above a place `p ∉ S₀`, every coefficient
place `λ` of `K` above a rational place `ℓ ≠ p` and every degree `i`, the inertia group at `v`
acts trivially on `H^i(S_U ×_F F̄, W)_λ`. -/
theorem cmHarrisKottwitzGoodReductionUnramified :
    CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U :=
  cmHarrisKottwitzGoodReductionUnramified_of_models D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry hRigid U
    (cmHarrisGoodReductionModels D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q ρ existence geometry hRigid U)
    smoothProperModelInertia.{wS, wR}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
