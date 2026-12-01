import Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions

/-!
# Normal-level invariants of the CM `λ`-adic level cohomology

For sufficiently small CM levels `V ≤ U` with `V` normal in `U`, restriction
`H^d(S_U ×_F F̄, W)_λ → H^d(S_V ×_F F̄, W)_λ` is injective with image the classes fixed by the
maps of the level arrows `⟨g⁻¹⟩ : V ⟶ V`, `g ∈ U`: the finite-level comparison
`H^d(S_U, W)_λ ≅ H^d(S_V, W)_λ^{U/V}` of Harris–Taylor 2001, III.2, p. 96, for the Library's
`λ`-adic level cohomology `cmHarrisLambdaLevelCohomology`. See
`HarrisTaylorCMLambdaNormalInvariantsStatement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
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

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

variable (l : FinitePlacesAbove K p) (degree : ℕ)

/-- Finite-level Galois descent for the `λ`-adic cohomology `H^d(S_U ×_F F̄, W)_λ`
(Harris–Taylor 2001, III.2, p. 96): for sufficiently small levels `V ≤ U` with `V` normal in
`U`, the map of the inclusion `V ⟶ U` is injective, and its image is the set of classes at
level `V` fixed by the maps of the arrows `⟨g⁻¹⟩ : V ⟶ V` for all `g ∈ U`. -/
def CMHarrisLambdaNormalInvariantsStatement : Prop :=
  let H := cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree
  ∀ (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal],
    Function.Injective (H.map (smallCMInclusion D hVU).op).hom.hom ∧
    Set.range (H.map (smallCMInclusion D hVU).op).hom.hom =
      {y | ∀ g : U.obj.subgroup,
        (H.map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom y = y}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
