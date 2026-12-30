import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzRegularStatement
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferLocalComparisons
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement

/-! # CM pullback at the output place and the Clozel spectral formula

The original Frobenius place for an output index `η` is indexed by `ηc`.
Thus the frame polynomial for it is indexed by `ηcc = η`. The pulled-back
representation and the spectrum are both evaluated at `vη`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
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
open Langlands.GaloisRepresentation (HasEulerPolynomialAt residueCardinality)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Automorphic Langlands.Unramified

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
local notation "fixedComparison(" i ")" => CMHarrisLambdaTowerFixedVectorComparison D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i

set_option hygiene false in
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
local notation "multiplicityObjects(" i ", " hfix ", " hcont ")" =>
  HarrisTaylorCMWeilLevel.cmHarrisLambdaHeckeMultiplicityObjects D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
    geometry hRigid lam i (FiniteCompletion K lam.1) continuous_id hfix U hcont (τλ)

set_option hygiene false in
local notation "levelContinuous(" i ")" => CMHarrisLambdaCohomologyContinuous D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence
  geometry (hRigid U) lam i

set_option hygiene false in
local notation "levelFinite(" i ")" => Module.Finite (FiniteCompletion K lam.1)
  (fixedVectors (τλ) (inverseOpposite U.obj).subgroup →ₗ[
    Langlands.Shimura.LevelHecke.LevelHeckeAlgebra (FiniteCompletion K lam.1)
      (inverseOpposite U.obj).subgroup]
    fixedVectors (cmHarrisLambdaTowerExtendScalars D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
      hRigid lam i (FiniteCompletion K lam.1)).V.representation (inverseOpposite U.obj).subgroup)

section Output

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

set_option linter.unusedVariables false in
/-- The middle-degree Euler formula for the CM pullback at the output place.
The polynomial and the output place now use the same embedding. -/
def CMHarrisKottwitzOutputPlaceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (_hreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf)),
  ∃ a : ℤ,
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ),
      (∀ i : ℕ, i ≠ n - 1 → fixedComparison(i) → Subsingleton (heckeMultiplicity(i)).V) ∧
      ((∀ i : ℕ, fixedComparison(i)) →
        (a ≠ 0 ↔ Nontrivial (heckeMultiplicity(n - 1)).V))) ∧
    ∃ S : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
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
        ∀ (η : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial η hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) c πp s P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            ∀ (hfix : ∀ i : ℕ, fixedComparison(i)) (hcont : levelContinuous(n - 1))
              [levelFinite(n - 1)],
              HasEulerPolynomialAt
                (Langlands.GaloisRepresentation.pullback (cmConjugation E F).toRingEquiv.toRingHom
                  (multiplicityObjects(n - 1, hfix (n - 1), hcont)))
                (harrisPlace p₀ η (Φ C.distinguished)).1
                (((P ^ a.natAbs).map (algebraMap K (FiniteCompletion K lam.1))).reverse)

set_option maxHeartbeats 2500000 in
/-- Take `θ = ηc` in the count comparison and pull back the multiplicity representation. -/
theorem cmHarrisKottwitzOutputPlace_of_regularMiddleDegree
    (hregular : CMHarrisKottwitzRegularMiddleDegreeStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U) :
    CMHarrisKottwitzOutputPlaceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv hn hρ hreg V _ _ πf hadm hirr
  obtain ⟨a, hocc, S, hchart⟩ := @hregular hdiv hn hρ hreg V _ _ πf hadm hirr
  refine ⟨a, hocc, S, ?_⟩
  intro p₀ hp₀ hp hunr ch hlevel πp hπp ha
  obtain ⟨hsph, hpoly⟩ := @hchart p₀ hp₀ hp hunr ch hlevel πp hπp ha
  refine ⟨hsph, ?_⟩
  intro η sq P hP ℓ hS hR lam hℓ hfix hcont hfinite
  let θ := η.comp (starRingEnd ℂ)
  have hθ : θ.comp (starRingEnd ℂ) = η :=
    RingHom.ext fun z => congrArg η (star_star z)
  apply hasEulerPolynomialAt_pullback_cmConjugation _ (rationalPrimePlace p₀)
  rw [finitePlaceEquiv_harrisPlace_conjugatedBase (E := E)]
  exact @hpoly θ sq P (by rw [hθ]; exact hP) ℓ hS hR lam hℓ hfix hcont hfinite

end Output

section Spectral

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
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

set_option linter.unusedVariables false in
/-- For a Clozel transfer the same polynomial has the specified roots and, for
nonzero multiplicity, gives the Euler factor after CM pullback. -/
def CMHarrisKottwitzClozelOutputStatement [CompactSpace (AdeleQuotient F)] : Prop :=
  ∀ (_hdiv : ∀ x : A, x ≠ 0 → IsUnit x)
    (_hn : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (c : CuspidalOperatorRealization.IsoClass F r) (j : K →+* ℂ)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V),
    IsClozelSimilitudeTransfer D C c j πf ρ U →
    ∃ (a : ℤ) (S₁ : Finset ℕ) (μ : HeckeCharacter F)
      (s : SpectralSystem (Global.FinitePlace F) (r + 1)),
      Harris.IsAlgebraic μ ∧ CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} c s ∧
      (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ),
        (∀ i : ℕ, i ≠ r → fixedComparison(i) → Subsingleton (heckeMultiplicity(i)).V) ∧
        ((∀ i : ℕ, fixedComparison(i)) →
          (a ≠ 0 ↔ Nontrivial (heckeMultiplicity(r)).V))) ∧
      ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S₁ →
        KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
        ∀ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) (r + 1),
        (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
          (inverseOpposite U.obj).subgroup.map
              (D.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (ch.level.comap (D.rationalInvolution.dividingLocalMap p₀
              ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
              Kaway) →
        ∀ πp : SmoothRep.{0, 0, 0} K
          (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
        (∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
          Nonempty (πf.Equiv (Representation.tprod
            (πp.representation.comp
              (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
            (πaway.ρ.comp ((MonoidHom.snd _ _).comp
              (D.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) →
        ∀ (η : ℂ →+* PadicAlgCl p₀)
          (hw : (harrisPlace p₀ η (Φ C.distinguished)).1 ∉ s.exceptional),
          ch.IsSphericalIrreducible (AlgebraicClosure K) πp ∧
          ∃ (sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
            IsKottwitzFramePolynomial η hΦ C.hodgeFunction
              (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) ch πp sq P ∧
            (∀ ϖ : (FiniteCompletion F (harrisPlace p₀ η (Φ C.distinguished)).1)ˣ,
              Valued.v (ϖ : FiniteCompletion F
                  (harrisPlace p₀ η (Φ C.distinguished)).1) =
                WithZero.exp (-1 : ℤ) →
              (P.map j).roots =
                ((s.eigenvalues _ hw : Multiset ℂˣ).map fun t =>
                  ((((residueCardinality
                      (harrisPlace p₀ η (Φ C.distinguished)).1 : ℝ) ^
                    ((r : ℝ) / 2) : ℝ) : ℂ) *
                    (μ.finiteComponent _ ϖ : ℂ) * (t : ℂ)))) ∧
            (a ≠ 0 →
              ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
                [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
                (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
                ∀ (hfix : ∀ i : ℕ, fixedComparison(i)) (hcont : levelContinuous(r))
                  [levelFinite(r)],
                  HasEulerPolynomialAt
                    (Langlands.GaloisRepresentation.pullback (cmConjugation E F).toRingEquiv.toRingHom
                      (multiplicityObjects(r, hfix r, hcont)))
                    (harrisPlace p₀ η (Φ C.distinguished)).1
                    (((P ^ a.natAbs).map (algebraMap K (FiniteCompletion K lam.1))).reverse))

set_option maxHeartbeats 3500000 in
/-- Use `IsClozelSimilitudeTransfer` unchanged at the output embedding. -/
theorem cmHarrisKottwitzClozelOutput_of_outputPlace [CompactSpace (AdeleQuotient F)]
    (hout : CMHarrisKottwitzOutputPlaceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U) :
    CMHarrisKottwitzClozelOutputStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv hn c j V _ _ πf htransfer
  obtain ⟨hadm, hirr, hρ, hreg, S₁, μ, s, hμ, hs, hmatch⟩ := htransfer
  obtain ⟨a, hocc, S, hchart⟩ := @hout hdiv hn hρ hreg V _ _ πf hadm hirr
  refine ⟨a, S₁ ∪ S, μ, s, hμ, hs, hocc, ?_⟩
  intro p₀ hp₀ hp hunr ch hlevel πp hπp η hw
  have hp₁ : p₀ ∉ S₁ := fun hmem => hp (Finset.mem_union_left _ hmem)
  have hp₂ : p₀ ∉ S := fun hmem => hp (Finset.mem_union_right _ hmem)
  obtain ⟨hsph, ⟨sq, P, hP⟩, hroots⟩ := @hmatch p₀ hp₀ hp₁ hunr ch hlevel πp hπp η hw
  exact ⟨hsph, sq, P, hP, hroots sq P hP,
    fun ha => (@hchart p₀ hp₀ hp₂ hunr ch hlevel πp hπp ha).2 η sq P hP⟩

end Spectral

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
