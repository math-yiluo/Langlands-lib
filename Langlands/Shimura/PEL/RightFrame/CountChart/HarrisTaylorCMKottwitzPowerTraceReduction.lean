import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzHeckeFrobeniusTraceStatement
import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzPowerTraceStatements
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSpectralIsolation
import Langlands.Shimura.PEL.HarrisCMTowerSemisimpleHeckeModel
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunctionProof
import Langlands.Shimura.Unitary.KottwitzFramePolynomialExistenceProof
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeExistenceProof
import Langlands.Shimura.Unitary.KottwitzSphericalTraceProof

/-! # From unrestricted Hecke–Frobenius comparison to power traces

Spectral isolation at the given level uses the base change of the count test, at the
same embedding as the normalized lift in the frame polynomial. The resulting projected
formula passes to the multiplicity spaces. The final step allows zero fixed space.
-/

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
open Langlands.GaloisRepresentation (padicAlgClComplexEquiv coefficientCompletionEmbedding)
open Langlands.Shimura.LevelHecke (heckeModelExtendScalars)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-- The prime number of a finite place of `ℚ`. -/
private theorem primesEquiv_rationalPrimePlace (p : ℕ) [Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace p) : Nat.Primes) : ℕ) = p := by
  unfold rationalPrimePlace
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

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
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeTraceAt(" s ", " c ", " v ", " a' ", " P ")" =>
  HarrisTaylorCMWeilLevel.CMHarrisKottwitzHeckeTraceAt D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam s c v a' P

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  HarrisTaylorCMWeilLevel.CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

set_option maxHeartbeats 4000000 in
/-- Kottwitz (5.5) for every isolating combination, conditional only on the
unrestricted comparison at this level. The coefficient and the exceptional set
are chosen before the chart, the auxiliary avoidance set and the coefficient place. -/
theorem cmHarrisKottwitzHeckeTrace_of_heckeFrobeniusTrace
    (hfrob : CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  classical
  have hmodel := cmHarrisTowerSemisimpleHeckeModel.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U
  have hspec := RightFrame.cmHarrisKottwitzSpectralIsolation.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U
  intro hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
  have hconj := KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one D.rank_gt_one
  -- The fixed vectors `N^i_λ` are finite-dimensional.
  have hfin : ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      Module.Finite (FiniteCompletion K lam.1) (towerFixed(i)) := by
    intro ℓ _ _ lam i
    have hmodel' := hmodel hdiv
    beta_reduce at hmodel'
    obtain ⟨N₀, B, _, _, _, _, hBfin, -, -, hBcmp⟩ := hmodel'
    obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
    obtain ⟨eL, -⟩ := heckeModelExtendScalars (k := K) (M := FiniteCompletion K lam.1)
      (tower(i)) KU (B i) e₀ he₀
    have := hBfin i
    exact Module.Finite.equiv eL
  obtain ⟨Sf, hSf⟩ := hfrob hdiv hn hρ s c
  obtain ⟨a, Sb, hSb⟩ := hspec hdiv hn hρ πf hadm hirr hfix s c S₁ hiso
  -- The identity at the chart places.
  have hchart : ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ Sf ∪ Sb →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
        (hsplit : (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway)
        (πp : SmoothRep.{0, 0, 0} K
          (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
        (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀)),
        πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))) →
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial (θ.comp (starRingEnd ℂ)) hΦ C.hodgeFunction hconj
            c' πp sq P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            heckeTraceAt(s, c, vθ, a, P) := by
    intro p₀ _ hp hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ _ _ lam hℓ
    have hadmp : πp.IsAdmissible :=
      RightFrame.isAdmissible_localComponent D U πf hadm hfix hsplit πp πaway e
    refine ⟨fun i => hfin ℓ lam i.val, ?_⟩
    let j0 : FiniteCompletion K lam.1 →+* ℂ :=
      (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
    refine ⟨j0, 1, fun k hk => ?_⟩
    -- Keep θ on the generic side and use one and the same count index for T, B and hP.
    obtain ⟨T, ⟨B⟩⟩ := KottwitzLocal.sphericalBaseChangeExistence.{0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ hn0 p₀ hunr c' (θ.comp (starRingEnd ℂ))
      C.hodgeFunction hconj k hk
    have h1 := hSf p₀ (fun hm => hp (Finset.mem_union_left _ hm)) hunr c' Kaway hsplit θ k hk
      T B ℓ lam hℓ
    have h2 := hSb p₀ (fun hm => hp (Finset.mem_union_right _ hm)) hunr c' Kaway hsplit πp
      πaway ⟨e⟩ B.fj ℓ lam
    have h3 := (KottwitzLocal.sphericalTraceIdentity.{0, 0, 0, 0, 0, 0, 0} hΦ B hconj
      hunr hk K πp hadmp sq P hP).2
      (j0.comp (algebraMap K (FiniteCompletion K lam.1)))
    have hnlam : (n : FiniteCompletion K lam.1) ≠ 0 := by
      have : CharZero (FiniteCompletion K lam.1) :=
        charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K lam.1)).injective
      exact Nat.cast_ne_zero.mpr hn0.ne'
    have h12 := mul_left_cancel₀ hnlam (h1.trans h2)
    rw [← h3, RingHom.comp_apply]
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_intCast] using
      congrArg j0 h12
  -- The auxiliary place: a chart place at a prime outside the exceptional sets.
  have hG1 := KottwitzUnramified.kottwitzGoodPrimesCofinite D
  have hG2 := KottwitzUnramified.unramifiedChartHeckeCommutative.{0, 0, 0, 0}
    D.toSecondKindInvolution n
  obtain ⟨S₂, hS₂⟩ := KottwitzUnramified.exists_goodPrimes_factorization D hG1 hG2
    (inverseOpposite U.obj) (AlgebraicClosure K) πf hadm hirr
  refine ⟨a, Sf ∪ Sb, fun ℓ _ _ lam T => ?_,
    fun p₀ _ hp hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam hℓ => ?_⟩
  · let f : Global.FinitePlace ℚ → ℕ :=
      fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
    let X : Finset ℕ := Sf ∪ Sb ∪ S₂ ∪ (insert ℓ T).image f
    obtain ⟨p₀, hp₀X, hp₀⟩ := Nat.exists_infinite_primes (X.sup _root_.id + 1)
    have hpX : p₀ ∉ X := fun hmem => by
      have hle : _root_.id p₀ ≤ X.sup _root_.id := Finset.le_sup hmem
      change p₀ ≤ X.sup _root_.id at hle
      omega
    have : Fact p₀.Prime := ⟨hp₀⟩
    have hpS : p₀ ∉ Sf ∪ Sb := fun hm => hpX (Finset.mem_union_left _
      (Finset.mem_union_left _ hm))
    have hpT : ∀ w ∈ insert ℓ T, w ≠ rationalPrimePlace p₀ := by
      rintro w hw rfl
      exact hpX (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hw, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hunr, c', ⟨Kaway, hsplit⟩, πp, πaway, ⟨e⟩⟩ :=
      hS₂ p₀ (fun hm => hpX (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    let θ : ℂ →+* PadicAlgCl p₀ := (padicAlgClComplexEquiv p₀).symm.toRingHom
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      ((KottwitzUnramified.residuePrime (rationalPrimePlace p₀) : ℕ) :
        AlgebraicClosure K) two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, Nat.cast_eq_zero] at hz
      exact KottwitzUnramified.residuePrime_ne_zero hz
    let sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K) :=
      ⟨Units.mk0 z hz0, hz⟩
    have hadmp : πp.IsAdmissible :=
      RightFrame.isAdmissible_localComponent D U πf hadm hfix hsplit πp πaway e
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hfix p₀ hunr c'
      ⟨Kaway, hsplit⟩ πp ⟨πaway, ⟨e⟩⟩
    obtain ⟨P, hP⟩ := KottwitzLocal.framePolynomialExistence D.toSecondKindInvolution n hΦ
      hn0 p₀ c' (θ.comp (starRingEnd ℂ)) C.hodgeFunction hconj K πp hadmp hsph sq
    have hdeg : 0 < P.natDegree := by
      rw [hP.monic_and_natDegree.2, KottwitzDual.kottwitzDim]
      refine Finset.prod_pos fun τ _ => Nat.choose_pos ?_
      have := KottwitzDual.cmHodge_add hΦ C.hodgeFunction hconj τ
      simp only [KottwitzDual.hodgeDegrees]
      omega
    exact ⟨rationalPrimePlace p₀, harrisPlace p₀ θ (Φ C.distinguished),
      fun hm => hpT _ (Finset.mem_insert_of_mem hm) rfl,
      hpT ℓ (Finset.mem_insert_self ℓ T), P, hP.monic_and_natDegree.1, hdeg,
      hP.eval_zero_ne_zero,
      hchart p₀ hpS hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ lam
        (hpT ℓ (Finset.mem_insert_self ℓ T))⟩
  · obtain ⟨Kaway, hsplit⟩ := hlevel
    obtain ⟨πaway, ⟨e⟩⟩ := hπp
    exact hchart p₀ hp hunr c' Kaway hsplit πp πaway e θ sq P hP ℓ lam hℓ

set_option maxHeartbeats 1600000 in
/-- Apply projection on an isolating combination to both clauses, keeping the original
place and the polynomial fixed. -/
theorem cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace
    (htrace : CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  have hiso := cmHarrisKottwitzIsolatingHeckeFunction.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U
  intro hdiv hn hρ V _ _ πf hadm hirr hfix
  obtain ⟨s, c, S₁, hdatum, hproj⟩ := hiso hdiv hn hρ πf hadm hirr hfix
  obtain ⟨a, S, haux, hchart⟩ := htrace hdiv hn hρ πf hadm hirr hfix s c S₁ hdatum
  refine ⟨a, S, fun ℓ _ _ lam T => ?_, fun p₀ hp hp₀ hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam
    hℓ => ?_⟩
  · obtain ⟨p, v, hpT, hℓp, P, hPm, hPdeg, hP0, htr⟩ := haux ℓ lam T
    exact ⟨p, v, hpT, hℓp, P, hPm, hPdeg, hP0,
      cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf s c
        (fun i => ⟨(hproj ℓ lam i).2.1, (hproj ℓ lam i).2.2⟩) v.1 a P htr⟩
  · exact cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U ℓ lam πf s c (fun i => ⟨(hproj ℓ lam i).2.1, (hproj ℓ lam i).2.2⟩) _ a P
      (@hchart p₀ hp hp₀ hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam hℓ)

set_option maxHeartbeats 1600000 in
/-- Add the zero fixed-space case and the two support clauses by the fixed-vector
lemmas, independently of the choice of polynomial. -/
theorem cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace
    (hfv : CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr
  by_cases hU : fixedVectors πf (inverseOpposite U.obj).subgroup = ⊥
  · have hzero (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ) (v : Global.FinitePlace F) (P : Polynomial K) :
        traceAt(v, 0, P) :=
      cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf hU v P
    refine ⟨0, ∅, fun ℓ _ _ lam T => ?_, fun p₀ _ _ _ c _ πp _ => ?_⟩
    · have : Infinite (Global.FinitePlace ℚ) :=
        Rat.HeightOneSpectrum.primesEquiv.infinite_iff.2 inferInstance
      obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (insert ℓ T)
      have hdeg : 0 < (Polynomial.X - Polynomial.C (1 : K)).natDegree := by
        rw [natDegree_X_sub_C]
        exact one_pos
      have hev : (Polynomial.X - Polynomial.C (1 : K)).eval 0 ≠ 0 := by simp
      exact ⟨p, Classical.arbitrary _, fun hpT => hp (Finset.mem_insert_of_mem hpT),
        fun hℓ => hp (hℓ ▸ Finset.mem_insert_self ℓ T), Polynomial.X - Polynomial.C 1,
        monic_X_sub_C 1, hdeg, hev, hzero ℓ lam _ _⟩
    · exact ⟨fun h0 => absurd rfl h0, fun θ _ P _ ℓ _ _ lam _ => hzero ℓ lam _ _,
        fun _ θ ℓ _ _ lam _ => hzero ℓ lam _ _⟩
  · obtain ⟨a, S, haux, hchart⟩ := @hfv hdiv hn hρ V _ _ πf hadm hirr hU
    refine ⟨a, S, haux, fun p₀ hp₀ hpS hunrF c hlevel πp hπp => ?_⟩
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hU p₀ hunrF c
      hlevel πp hπp
    exact ⟨fun _ => hsph, @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp,
      fun hns => absurd hsph hns⟩

/-- The reduction from the unrestricted comparison to all the power traces, at a
single level with both universes unchanged. -/
def CMHarrisKottwitzPowerTraceReductionStatement : Prop :=
  CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U →
  CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U

/-- Combine the three steps with the same tower and coefficient data. -/
theorem cmHarrisKottwitzPowerTraceReduction :
    CMHarrisKottwitzPowerTraceReductionStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hfrob
  have hprojected := cmHarrisKottwitzHeckeTrace_of_heckeFrobeniusTrace.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U hfrob
  have hfixed := cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U hprojected
  exact cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U hfixed

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
