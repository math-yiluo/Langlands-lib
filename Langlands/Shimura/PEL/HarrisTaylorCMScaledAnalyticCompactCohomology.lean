import Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactComplex
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdicRepresentation

/-! # Adic and `λ`-adic compactly supported analytic cohomology over scaled CM levels

The compactly supported analytic complexes of Harris's coefficient diagram over scaled CM
levels give, in each degree, the cohomology of every torsion stage, its limit over the stages
and the extension of scalars of that limit to the completion `K_λ` at a place `λ` of the
coefficient field above `p`. Each is a functor of the scaled level. See
`HarrisTaylorCMScaledAnalyticCompactCohomology.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.Global AdelicFunctoriality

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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Shimura.Coefficients Langlands.Geometry

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "coefficientRing" => HarrisCoefficientIntegers K p

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

local notation "tower" => cmHarrisScaledAnalyticCompactComplexTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

/-- In degree `degree`, the compactly supported analytic cohomology of every torsion stage of
Harris's coefficient diagram, as a functor of the scaled level and the stage. -/
def cmHarrisScaledAnalyticCompactCohomologyStages (degree : ℕ) :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ℕᵒᵖ ⥤ ModuleCat.{1} (ULift.{1, 0} coefficientRing) :=
  tower ⋙ (Functor.whiskeringRight ℕᵒᵖ _ _).obj
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ULift.{1, 0} coefficientRing))
      (degree : ℤ))

local notation "stages" => cmHarrisScaledAnalyticCompactCohomologyStages D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid
  p ρ

/-- The value at a scaled level and a stage is the cohomology of the compactly supported
complex of that stage. -/
theorem cmHarrisScaledAnalyticCompactCohomologyStages_obj (degree : ℕ)
    (X : (CMScaledLevel D ρ p)ᵒᵖ) (k : ℕᵒᵖ) :
    (((stages) degree).obj X).obj k =
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ULift.{1, 0} coefficientRing))
        (degree : ℤ)).obj ((cmHarrisScaledAnalyticCompactComplex D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry
          hRigid p ρ X.unop).obj k) := rfl

/-- The torsion limit `lim_k H^d_c(X_U^an, W_k)` of the compactly supported analytic cohomology,
as a functor of the scaled level. -/
def cmHarrisScaledAnalyticAdicCompactCohomology (degree : ℕ) :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1, 0} coefficientRing) :=
  (stages) degree ⋙ lim

local notation "adic" => cmHarrisScaledAnalyticAdicCompactCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal existence geometry hRigid
  p ρ

/-- At a scaled level the torsion limit is the limit over the stages. -/
theorem cmHarrisScaledAnalyticAdicCompactCohomology_obj (degree : ℕ)
    (X : (CMScaledLevel D ρ p)ᵒᵖ) :
    ((adic) degree).obj X = limit (((stages) degree).obj X) := rfl

/-- The ring map from the lifted coefficient ring `ULift (∏_{l | p} O_{K,l})` to the completion
`K_λ` through the `λ`-component. -/
def harrisLiftedCoefficientComponentMap (l : FinitePlacesAbove K p) :
    ULift.{1, 0} coefficientRing →+* FiniteCompletion K l.1 :=
  (harrisCoefficientComponentMap K p l).comp ULift.ringEquiv.toRingHom

/-- The `λ`-adic compactly supported analytic cohomology
`K_λ ⊗ lim_k H^d_c(X_U^an, W_k)`, as a functor of the scaled level. -/
def cmHarrisScaledAnalyticLambdaCompactCohomology (l : FinitePlacesAbove K p) (degree : ℕ) :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{1} (FiniteCompletion K l.1) :=
  (adic) degree ⋙ ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)

/-- At a scaled level the `λ`-adic cohomology is the extension of scalars of the torsion
limit. -/
theorem cmHarrisScaledAnalyticLambdaCompactCohomology_obj (l : FinitePlacesAbove K p)
    (degree : ℕ) (X : (CMScaledLevel D ρ p)ᵒᵖ) :
    (cmHarrisScaledAnalyticLambdaCompactCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ l
      degree).obj X =
      (ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)).obj
        (((adic) degree).obj X) := rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
