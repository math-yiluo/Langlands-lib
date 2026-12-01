import Langlands.Shimura.PEL.HarrisTaylorCMEllAdicGaloisCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMTameIntegralTower
import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smooth proper models of a Harris CM level with extended torsion coefficients

For a small CM level `U`, this module states the geometric input of the first paragraph of
Kottwitz (1992), §5, one torsion stage at a time: there is a finite set of rational primes
such that for each place `v` of `F` above a prime `p` outside it, each coefficient prime
`ℓ ≠ p` and each torsion stage `r`, there is a smooth proper model of `S_U` over the
localization `O_(v)` on which the `r`-th stage of Harris's coefficient system extends as a
finite locally constant étale sheaf killed by an integer prime to `v`. The model may depend
on `ℓ` and `r`. See `HarrisTaylorCMGoodReductionModels.md`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology EtaleInverseImage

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

set_option hygiene false in
/-- The represented CM level over `Spec F`, with its structure map. -/
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
  (chosenCMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)).obj U

set_option hygiene false in
/-- Harris's coefficient system on the level `U` for the coefficient prime of `ℓ`. -/
local notation "coefficientSystem(" ℓ ")" => cmHarrisCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
  (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U)

set_option linter.unusedVariables false in
/-- **Smooth proper models with extended torsion coefficients** (Kottwitz 1992, §5, first
paragraph, printed p. 661; the moduli problem and its sheaves: Kottwitz, *Points on some
Shimura varieties over finite fields*, §§5–6). Under the division hypothesis on `A` and
`3 ≤ n` or a second chart index, there is a finite set `S₀` of finite places of `ℚ` such that
for every place `p ∉ S₀`, every place `v` of `F` above `p`, every finite place `ℓ ≠ p` of `ℚ`
and every exponent `r`, there are a smooth proper scheme `f : 𝒳 ⟶ Spec O_(v)` over the
localization `O_(v) = CMIntegralTraitRing v` whose generic fibre is the level `S_U` (a pullback
square with `S_U ⟶ Spec F` and `Spec F ⟶ Spec O_(v)`, with `j : S_U ⟶ 𝒳`), a finite locally
constant étale sheaf `𝓜` of modules over `∏_{λ | ℓ} O_{K,λ}` on `𝒳` and an integer `N` with
`N • 𝟙 = 0` on `𝓜` and `N ∉ v`, such that `j⁻¹ 𝓜` is isomorphic to the `r`-th torsion stage
of Harris's coefficient system on `S_U` for the coefficient prime of `ℓ`. The set `S₀` does
not depend on `ℓ` or `r`. -/
def CMHarrisGoodReductionModelsStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished),
  ∃ S₀ : Finset (Global.FinitePlace ℚ), ∀ p : Global.FinitePlace ℚ, p ∉ S₀ →
    ∀ (v : FinitePlacesAbove F p) (ℓ : Global.FinitePlace ℚ), ℓ ≠ p → ∀ r : ℕᵒᵖ,
      ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (CMIntegralTraitRing v.1)))
        (j : (levelOver).left ⟶ 𝒳)
        (𝓜 : EtaleDerivedSections.ModuleSheaf 𝒳 (HarrisCoefficientIntegers K ℓ)) (N : ℕ),
        Smooth f ∧ IsProper f ∧
        IsPullback j (levelOver).hom f (cmIntegralTraitGenericMap v.1) ∧
        IsFiniteLocallyConstantEtaleSheaf 𝓜 ∧ N • 𝟙 𝓜 = 0 ∧
        (N : 𝓞 F) ∉ v.1.asIdeal ∧
        Nonempty ((inverseImage j (HarrisCoefficientIntegers K ℓ)).obj 𝓜 ≅
          (coefficientSystem(ℓ)).obj r)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
