import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction

/-! # Unrestricted Hecke–Frobenius comparison on the normalized CM tower -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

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
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  HarrisTaylorCMWeilLevel.cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  RightFrame.cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

set_option linter.unusedVariables false in
/-- The alternating comparison of Kottwitz (Invent. Math. 108 (1992), §5,
(5.1)–(5.3), with Lemma 3.2 and Matsushima) on the normalized Harris CM tower.
At each small level the finite exception set may depend on the whole Hecke
combination. It works for all allowed charts and all positive powers. The
count datum uses `θ.comp (starRingEnd ℂ)` while the geometric Frobenius
on the generic fibre is at `vθ`. -/
def CMHarrisKottwitzHeckeFrobeniusTraceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K),
  ∃ S : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
    KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
    ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
      (hsplit : (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
          ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ), 0 < j →
      ∀ (T : KottwitzLocal.TestDatum.{0, 0, 0, 0}
          c' (θ.comp (starRingEnd ℂ)) C.hodgeFunction j)
        (B : KottwitzLocal.SphericalBaseChange hΦ T)
        (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
        (n : FiniteCompletion K lam.1) *
            ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
              heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j) =
          ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
            localTrace(i.val, s, c, hsplit, B.fj)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
