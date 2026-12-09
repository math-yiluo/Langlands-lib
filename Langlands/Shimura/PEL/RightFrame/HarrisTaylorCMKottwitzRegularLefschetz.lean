import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularSupport

/-! # Kottwitz's Lefschetz formula for regular support on the Harris CM tower

The auxiliary place `w` restricts the rational classes in the Lefschetz count. The
first proposition gives the geometric side of Kottwitz's trace formula, and the
second gives the alternating finite Hecke trace on automorphic cohomology. Both use
the Harris right-frame level and geometric Frobenius conventions.

See `HarrisTaylorCMKottwitzRegularLefschetz.md` for the hypotheses and sources.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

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
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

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
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
/-- The Hecke element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K_λ`. -/
local notation "heckeElement(" s ", " c ")" =>
  levelHeckeCombination (inverseOpposite U.obj) (FiniteCompletion K lam.1) s c

set_option hygiene false in
/-- The finite-adelic test function `h * (f ⊗ 1_{K^{p₀}})`, with values sent to `ℂ` by `ι`. -/
local notation "finiteTest(" ι ", " s ", " c ", " f ")" =>
  KottwitzGlobal.heckeConvolution ι heckeElement(s, c)
    (KottwitzGlobal.splitLocalTest D.rationalInvolution p₀ Kaway f)

set_option hygiene false in
/-- `|ker¹(ℚ, G)|` for the rational similitude group `G`. -/
local notation "hasseKernelCard" =>
  ((Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℕ) : ℂ)

set_option hygiene false in
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i

/-! ## The Lefschetz number and the geometric side -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.2) and Lemma 4.1 for Hecke elements of regular support.**
The Lefschetz number of `h ∘ Φ_v^j` is `|ker¹(ℚ, G)|` times the geometric side of (4.1).
`HasRegularSupportAt D U q₀ cq w s c` forces each contributing rational class in (5.1)
to be regular semisimple. The local matching for `B` at `p₀` and the stable orbital
values of the real packet average therefore range over regular semisimple elements.
The count test uses `θ.comp (starRingEnd ℂ)` for the generic Frobenius at `vθ`.
The geometric side uses the product Haar measure with `K_U` of volume one.
See Invent. Math. 108 (1992), printed pp. 658–663. -/
def CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (q₀ : ℕ) [Fact q₀.Prime]
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove F (rationalPrimePlace q₀))
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K),
    HasRegularSupportAt D U q₀ cq w s c →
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
        (B : KottwitzLocal.SphericalBaseChange hΦ T),
        KottwitzLocal.RegularStableOrbitalMatchingIdentity B →
        ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
          [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
          (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
          ∀ ι : FiniteCompletion K lam.1 →+* ℂ,
            letI : _root_.Algebra K ℂ :=
              (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
            ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
              (μ₁ : Measure (KottwitzReal.normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
              (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction D.rationalInvolution χ),
              KottwitzReal.HasCentralCharacter D.rationalInvolution
                (D.coefficientRepresentation ρ) χ →
              0 < m →
              KottwitzReal.HasRegularStableOrbitalValues D C ρ μ₁ (KottwitzReal.packetAverage D fInf) →
              ∃ μH : Measure (KottwitzGlobal.QuotientPoints D.rationalInvolution),
                KottwitzGlobal.IsProductHaar D.rationalInvolution μ₁ KU μH ∧
                ∃ Γ : KottwitzGlobal.GeometricSide D.rationalInvolution μH
                    (KottwitzReal.packetAverage D fInf) finiteTest(ι, s, c, B.fj),
                  ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
                      heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j)) =
                    hasseKernelCard * Γ.value

/-! ## The Lefschetz number and the automorphic cohomology trace -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.3) with (4.1) and Lemma 3.2, for regular support.**
If the real packet average has trace `ep(P ⊗ ξ) / N` in the inverse central character,
then `N` times the embedded Lefschetz number of `h ∘ Φ_v^j` is `|ker¹(ℚ, G)|` times the
alternating trace of `h ∘ f_j` on the `K_U`-fixed automorphic cohomology of one copy.
The local factor `f_j = B.fj` is the spherical base change of the count test at
`θ.comp (starRingEnd ℂ)` for the generic Frobenius at `vθ`.
See Invent. Math. 108 (1992), printed pp. 659–663. -/
def CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (q₀ : ℕ) [Fact q₀.Prime]
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (w : FinitePlacesAbove F (rationalPrimePlace q₀))
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K),
    HasRegularSupportAt D U q₀ cq w s c →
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
        (B : KottwitzLocal.SphericalBaseChange hΦ T),
        KottwitzLocal.RegularStableOrbitalMatchingIdentity B →
        ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
          [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
          (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
          ∀ ι : FiniteCompletion K lam.1 →+* ℂ,
            letI : _root_.Algebra K ℂ :=
              (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
            ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
              (μ₁ : Measure (KottwitzReal.normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
              (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction D.rationalInvolution χ)
              (N : ℕ),
              KottwitzReal.HasCentralCharacter D.rationalInvolution
                (D.coefficientRepresentation ρ) χ →
              0 < m → 0 < N →
              KottwitzReal.HasRegularStableOrbitalValues D C ρ μ₁ (KottwitzReal.packetAverage D fInf) →
              (∀ P : KottwitzReal.RealRepresentation.{0, 0, 0, 0} D C,
                KottwitzReal.HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹ →
                P.HasTrace μ₁ (KottwitzReal.packetAverage D fInf)
                  (KottwitzReal.eulerPoincare D C ρ P / (N : ℂ))) →
              (N : ℂ) * ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
                  heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j)) =
                hasseKernelCard * ∑ i : Fin (2 * (n - 1) + 1), (-1 : ℂ) ^ i.val *
                  LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit s c B.fj
                    fun χ₀ : KottwitzReal.positiveRealScalars →* ℂˣ =>
                      automorphicCohomology(χ₀, i.val))
end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
