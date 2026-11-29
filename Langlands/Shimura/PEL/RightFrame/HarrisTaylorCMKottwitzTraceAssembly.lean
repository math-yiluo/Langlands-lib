import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceAssembly
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceComparison
import Langlands.Cohomology.Weights.PowerTraces
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # Reducing the Harris Frobenius comparison to power traces -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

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
open Langlands.GaloisRepresentation (chosenClosureEmbedding)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

private theorem choose_coefficient_place_away_from {K : Type} [Field K] [NumberField K]
    (p : Global.FinitePlace ℚ) : ∃ (ℓ : Global.FinitePlace ℚ) (_ : FinitePlacesAbove K ℓ), ℓ ≠ p := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h23 : rationalPrimePlace 2 ≠ rationalPrimePlace 3 := by
    intro hEq
    have hEq' := Rat.HeightOneSpectrum.primesEquiv.symm.injective hEq
    exact (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val hEq')
  by_cases he : rationalPrimePlace 2 = p
  · exact ⟨rationalPrimePlace 3, placeAbove K _, fun h => h23 (he.trans h.symm)⟩
  · exact ⟨rationalPrimePlace 2, placeAbove K _, he⟩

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
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "fixedComparison(" i ")" => CMHarrisLambdaTowerFixedVectorComparison D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i

set_option hygiene false in
local notation "harrisMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
local notation "levelUnramified(" v ", " i ")" => CMHarrisLambdaCohomologyUnramifiedAt D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i v

section AtPlace

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ) {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

local notation "Rλ" => FiniteCompletion K lam.1
local notation "degrees" => Fin (2 * (n - 1) + 1)

set_option hygiene false in
local notation "FrobOnMultiplicity(" v ", " i ")" =>
  (geometricFrobenius (ModuleCat.{0} Rλ) v (harrisMultiplicity(i))
    (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))).hom

set_option hygiene false in
local notation "powerTracesAt(" v ", " P ")" =>
  CMHarrisKottwitzAtPlacePowerTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v w a P

set_option hygiene false in
local notation "frobeniusComparison(" v ", " H ")" =>
  CMHarrisKottwitzFrobeniusComparison D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v H

set_option hygiene false in
local notation "virtualIdentity(" v ", " j ", " P ", " H ")" =>
  CMHarrisKottwitzVirtualIdentity (n - 1) v w a
    (j.comp (algebraMap K (FiniteCompletion K lam.1))) P (fun i => (H i).map j)

end AtPlace

set_option hygiene false in
local notation "powerTracesAt(" v ", " P ")" =>
  CMHarrisKottwitzAtPlacePowerTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v w a P

set_option linter.unusedVariables false in
set_option maxHeartbeats 3000000 in
/-- Uniform inputs for the assembly of the exact trace comparison. The standard derived-category
witness in the published conclusion is not an additional premise here. Instead supply the power
traces over the two arbitrary universes and over the standard localization choices. The latter
can be obtained by proving a universe-polymorphic geometric and spectral comparison. -/
def CMHarrisKottwitzPowerTraceInputs : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (w : ℤ)
    (_hw : ∀ (g : (D.rationalInvolution.baseChange K).similitudes) (t : Kˣ),
      ((g.1.1 : K ⊗[ℚ] A) = algebraMap K (K ⊗[ℚ] A) t) →
        ∀ x : W, ρ.rationalAction g x = ((t : K) ^ w) • x)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf)),
  ∃ (a : ℤ) (S : Finset ℕ),
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ),
      (∃ (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p), ℓ ≠ p ∧
        ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.eval 0 ≠ 0 ∧ powerTracesAt(v.1, P)) ∧
      ∀ i : ℕ, 2 * (n - 1) < i → fixedComparison(i) → Subsingleton (harrisMultiplicity(i)).V) ∧
    ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n,
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway) →
      ∀ πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
      (∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
        Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) →
      a ≠ 0 →
        c.IsSphericalIrreducible (AlgebraicClosure K) πp ∧
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) c πp s P →
          (∀ (ℓ : Global.FinitePlace ℚ) (lam : FinitePlacesAbove K ℓ),
            ℓ ≠ rationalPrimePlace p₀ →
            letI : ∀ U' : SmallCMLevel D, HasDerivedCategory (levelSheaf(ℓ, U')) :=
              fun U' => HasDerivedCategory.standard (levelSheaf(ℓ, U'))
            letI := HasDerivedCategory.standard (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))
            powerTracesAt(vθ, P)) ∧
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ → powerTracesAt(vθ, P)

set_option maxHeartbeats 3500000 in
/-- The exact published trace comparison follows from the uniform power-trace inputs, without
changing the telescope or identifying the two derived-category universes. -/
theorem cmHarrisKottwitzTraceComparison_of_powerTraces
    (hpow : CMHarrisKottwitzPowerTraceInputs.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U) :
    CMHarrisKottwitzTraceComparisonStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv hn hρ w hw V _ _ πf hadm hirr
  obtain ⟨a, S, haux, hchart⟩ := @hpow hdiv hn hρ w hw V _ _ πf hadm hirr
  refine ⟨a, S, ?_, ?_⟩
  · intro ℓ hS hR lam
    obtain ⟨⟨p, v, hℓ, P, hPm, hPdeg, hP0, hPv⟩, habove⟩ := @haux ℓ hS hR lam
    obtain ⟨j, H, hFrob, hvirt⟩ := cmHarrisKottwitz_atPlace_of_powerTrace
      D C preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor q ρ existence
      geometry hRigid U ℓ lam πf v.1 w a P hPm hP0 hPv
    exact ⟨⟨p, v, hℓ, j, H, P, hPm, hPdeg, hFrob, hvirt⟩, habove⟩
  · intro p₀ hp₀ hp hunr c hlevel πp hπp ha
    obtain ⟨hspherical, hpolys⟩ := @hchart p₀ hp₀ hp hunr c hlevel πp hπp ha
    refine ⟨hspherical, ?_⟩
    intro θ s P hP
    have hPm := hP.monic_and_natDegree.1
    have hP0 := hP.eval_zero_ne_zero
    obtain ⟨hstd, hall⟩ := hpolys θ s P hP
    constructor
    · obtain ⟨ℓ, lam, hℓ⟩ := choose_coefficient_place_away_from (K := K) (rationalPrimePlace p₀)
      refine ⟨ℓ, lam, hℓ, ?_⟩
      let : ∀ U' : SmallCMLevel D, HasDerivedCategory (levelSheaf(ℓ, U')) :=
        fun U' => HasDerivedCategory.standard (levelSheaf(ℓ, U'))
      let := HasDerivedCategory.standard (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))
      exact cmHarrisKottwitz_atPlace_of_powerTrace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ w a P hPm hP0 (hstd ℓ lam hℓ)
    · intro ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_atPlace_of_powerTrace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ w a P hPm hP0 (@hall ℓ hS hR lam hℓ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
