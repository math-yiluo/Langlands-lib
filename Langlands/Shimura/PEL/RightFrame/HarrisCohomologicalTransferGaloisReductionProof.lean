import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisReductionStatement
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferCoefficientWeight
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferHeckeOperators
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferIsolatedCohomology
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferLocalComparisons
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferRealInput
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyProof
import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGoodPrimesProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSidesReduction
import Langlands.Shimura.PEL.HarrisFormArithmetic
import Langlands.Shimura.PEL.HarrisRegularFormHasseKernel
import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedProof
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleProof
import Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeExistenceProof
import Langlands.Shimura.Unitary.KottwitzSphericalTraceParameter

/-! # The Galois representation of the cohomological transfer -/

noncomputable section

universe wS wR uV

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.CategoryTheory _root_.Algebra Filter NumberField _root_.Polynomial Opposite
open Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Automorphic Langlands.GaloisRepresentation Langlands.Geometry
open Langlands.Cohomology.Weights
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.Coefficients Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.RestrictedLevelColimit Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.LevelHecke Langlands.Shimura.ScalarExtensionFixedVectors
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped NumberField TensorProduct Valued

section Datum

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
  [Module.Finite ℚ A]

section GeometricInputs

variable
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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "G" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => Field.absoluteGaloisGroup F
local notation "degrees" => Fin (2 * r + 1)
local notation "hasseCard" => Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ
  D.rationalGroupScheme)
local notation "levelSheaf(" K ", " p ", " U ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U)
      (HarrisCoefficientIntegers K p)

include preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor q
  existence geometry hRigid

set_option maxHeartbeats 2000000 in
/-- Isolation on the refined level and the bounded trace comparison give the
Galois representation, using the averaged real test in the Lefschetz trace. -/
theorem harrisCohomologicalTransferGalois_of_realInput
    (htrace : CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR})
    (hpurity : CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR})
    (hisolation : CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement)
    (hReal : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
      (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
      letI : Algebra K ℂ := j.toAlgebra
      KottwitzReal.IsIrreducibleCoefficient D ρ →
        KottwitzReal.HasRegularLefschetzRealInput D C ρ)
    (hmatching : KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0})
    (hbounded : Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0})
    (hnormalize : HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0}) :
    HarrisCohomologicalTransferGaloisStatement.{uV} D C := by
  classical
  intro _ hdiv hn c K _ _ j V _ _ πf W _ _ _ ρ U htransfer hfixed hcoh ℓ _ ιℓ
  obtain ⟨hadm, hirr, hρ, hreg, Sexceptional, μ, s, hμ, hs, hmatch⟩ := htransfer
  obtain ⟨lam, f, hp, hf, he⟩ := exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm j
  let B := PadicAlgCl ℓ
  let Klam := FiniteCompletion K lam
  let ι : Klam →+* ℂ := ιℓ.symm.toRingHom.comp f
  have hj : j = ι.comp (algebraMap K Klam) := RingHom.ext fun x => (he x).symm
  subst j
  let j := ι.comp (algebraMap K Klam)
  let : Algebra Klam B := f.toAlgebra
  let : Algebra K ℂ := j.toAlgebra
  let lamAbove : FinitePlacesAbove K (rationalPrimePlace ℓ) :=
    ⟨lam, (liesOver_rationalPrimePlace_iff ℓ lam).mpr (hp ▸ natCast_residueCharacteristic_mem lam)⟩
  let : ∀ U₀ : SmallCMLevel D, HasDerivedCategory.{wS}
      (levelSheaf(K, rationalPrimePlace ℓ, U₀)) := fun U₀ => smallHomDerivedCategory _
  let : HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K (rationalPrimePlace ℓ))) :=
    smallHomDerivedCategory _
  obtain ⟨χ, μ₁, mInf, fInf, N, hHaar, hχ, hmInf, hN, hvalues, hInfTrace⟩ :=
    hReal j ρ hn (ρ.isIrreducible_act_of_algebraicClosure hρ ℂ)
  let : μ₁.IsHaarMeasure := hHaar
  obtain ⟨q₀, hq₀, cq, aux, Lq, U', e, supports, coeffs, Sisolation,
    -, hepos, hsupport, hpowers, hisolatedTrace⟩ :=
    hisolation D C ρ U hdiv hn hρ hreg j πf hadm hirr hfixed (by simpa using hcoh)
  let J := inverseOpposite U'.obj
  let : IsSimpleRing A := D.simple
  obtain ⟨weight, hweight⟩ := AlgebraInvolution.exists_rationalAction_scalarWeight ρ hreg hρ
  obtain ⟨Spurity, hpure⟩ := hpurity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U' hdiv hρ weight hweight
  obtain ⟨Sgeo, hunram⟩ := cmHarrisKottwitzGoodReductionUnramified.{wS, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
    U' hdiv hn
  obtain ⟨Soriginal, horiginal⟩ := harrisMiddleDegreeGoodPrimes D U πf hadm hirr
  obtain ⟨Srefined, hrefined⟩ := harrisMiddleDegreeGoodPrimes D U' πf hadm hirr
  have hlevels := D.rationalInvolution.eventually_finiteLocalMap_subgroup_eq J (inverseOpposite U.obj)
  let Slocal := (eventually_cofinite.mp hlevels).toFinset
  let a := hasseCard * e
  have ha : 0 < a := by
    let : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    let : Finite (HarrisRegularFormClasses D) := (harrisFormArithmetic D).1
    let : Finite (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) :=
      Finite.of_equiv _ (D.harrisRegularFormHasseEquiv C hdiv)
    let : Nonempty (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) :=
      ⟨Langlands.GroupScheme.NumberFieldHasseKernel.trivial⟩
    exact Nat.mul_pos Nat.card_pos hepos
  let X (i : ℕ) := cmHarrisLambdaTowerCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q (rationalPrimePlace ℓ) ρ existence geometry
    hRigid lamAbove i
  let Y (i : ℕ) := (extendScalarsActionFunctor Klam Γ).obj (X i)
  let YB (i : ℕ) := (extendScalarsActionFunctor B Γ).obj (Y i)
  have hcomparison (i : ℕ) := cmHarrisLambdaTowerAdmissibleContinuous.{wS, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q (rationalPrimePlace ℓ) ρ
    existence geometry hRigid lamAbove i hdiv
  let (i : ℕ) : Module.Finite Klam (fixedVectors (X i).V.representation J.subgroup) :=
    (hcomparison i).2.1.2 J.openSubgroup
  let (i : ℕ) : Module.Finite Klam (fixedVectors (Y i).V.representation J.subgroup) :=
    finite_fixedVectors_extendScalars Klam Γ (X i) J.subgroup
  let (i : ℕ) : Module.Finite B (fixedVectors (YB i).V.representation J.subgroup) :=
    finite_fixedVectors_extendScalars B Γ (Y i) J.subgroup
  let cohomology (i : degrees) : Objects F B :=
    continuousOrbitsObjects ((fixedVectorsActionFunctor B Γ J.subgroup).obj (YB i.val))
      (hasContinuousOrbits_fixedVectors_extendScalars B (Y i.val) J.subgroup hf
        (hasContinuousOrbits_fixedVectors_extendScalars Klam (X i.val) J.subgroup continuous_id
          ((hcomparison i.val).2.2 J)))
  let H₁ := levelHeckeCombination J ℂ (supports 1) (coeffs 1)
  let T (i : degrees) : Module.End B (cohomology i).val :=
    fixedHeckeAction (YB i.val) J.subgroup (changeCoefficientRing J.subgroup ιℓ.toRingHom H₁)
  have hT (i : degrees) (g : Γ) : Commute (T i) ((cohomology i).val.representation g) :=
    fixedHeckeAction_commute (YB i.val) J.subgroup _ g
  let dim := ∑ i, (cohomology i).val.rank
  let testIndices := ((Finset.Ioc dim (2 * dim + 1)).sigma supports).filter
    fun x => coeffs x.1 x.2 ≠ 0
  have hregular (x : testIndices) :
      HasRegularSupportAt D U' q₀ cq aux {x.val.2} (fun _ => (1 : K)) := by
    intro g hg _
    have hx := Finset.mem_filter.mp x.property
    have hg' := Finset.mem_singleton.mp hg
    subst g
    exact hsupport x.val.1 x.val.2 (Finset.mem_sigma.mp hx.1).2 hx.2
  choose Strace hStrace using fun x : testIndices =>
    htrace D C preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor q ρ
      existence geometry hRigid U' hdiv hn hρ q₀ cq aux {x.val.2} (fun _ => (1 : K)) (hregular x)
  let SallTrace := testIndices.attach.biUnion Strace
  let badQ := (Sgeo ∪ Slocal).image fun p => (Rat.HeightOneSpectrum.primesEquiv p).val
  let bad := SallTrace ∪ (Spurity ∪ (Sisolation ∪ (Soriginal ∪
    (Srefined ∪ (Sexceptional ∪ (badQ ∪ {ℓ}))))))
  refine ⟨a, Exists.imp (fun _ hR => ⟨ha, hR⟩) ?_⟩
  apply hnormalize F r c s hs K j μ hμ ℓ ιℓ a
    (GaloisRepresentation.pullback (cmConjugation E F).toRingEquiv.toRingHom
      (isolatedCohomology cohomology T hT N)) ha
  filter_upwards [eventually_residueCharacteristic_not_mem (K := F) bad] with w hw
  generalize hpchar : residueCharacteristic w = p at hw
  let : Fact p.Prime := ⟨hpchar ▸ CharP.prime_ringChar (𝓞 F ⧸ w.asIdeal)⟩
  have hpw : (p : 𝓞 F) ∈ w.asIdeal := hpchar ▸ natCast_residueCharacteristic_mem w
  simp only [bad, Finset.mem_union, Finset.mem_singleton, not_or] at hw
  obtain ⟨hpTrace, hpPurity, hpIsolation, hpOriginal, hpRefined, hpExceptional, hpBadQ, hpℓ⟩ := hw
  have hℓp : rationalPrimePlace ℓ ≠ rationalPrimePlace p := fun heq =>
    hpℓ (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective heq.symm))
  have hpQ : rationalPrimePlace p ∉ Sgeo ∪ Slocal := fun hpMem =>
    hpBadQ (Finset.mem_image.mpr ⟨rationalPrimePlace p, hpMem,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)⟩)
  obtain ⟨hpGeo, hpLocal⟩ := Finset.notMem_union.mp hpQ
  have hlocalEq :
      J.subgroup.map (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom =
        (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom := by
    simpa only [Slocal, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hpLocal
  obtain ⟨hunr, ch, ⟨Kaway, hsplit⟩, πp, πaway, hfactor⟩ := horiginal p hpOriginal
  obtain ⟨-, ch', ⟨Kaway', hsplit'⟩, -⟩ := hrefined p hpRefined
  have hlev : ch'.level = ch.level := by
    rw [D.chartLevel_eq_map_finiteLocalMap p J ch' ⟨Kaway', hsplit'⟩,
      hlocalEq, ← D.chartLevel_eq_map_finiteLocalMap p _ ch ⟨Kaway, hsplit⟩]
  rw [hlev] at hsplit'
  obtain ⟨η, hη⟩ := exists_harrisPlace_eq p (Φ C.distinguished) w hpw
  rw [hη]
  intro hws
  obtain ⟨-, ⟨sq, P, hP⟩, hroots⟩ :=
    hmatch p hpExceptional hunr ch ⟨Kaway, hsplit⟩ πp ⟨πaway, hfactor⟩ η hws
  refine ⟨P, hroots sq P hP, ?_⟩
  let θ := η.comp (starRingEnd ℂ)
  have hθ : θ.comp (starRingEnd ℂ) = η :=
    RingHom.ext fun z => congrArg η (star_star z)
  let v := harrisPlace p θ (Φ C.distinguished)
  let γ := DecompositionGroupAction.localRestriction (harrisPlace p θ (Φ C.distinguished)).val
      (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v.val))
      (geometricFrobeniusLift v.val)
  apply hasEulerPolynomialAt_pullback_cmConjugation _ (rationalPrimePlace p)
  rw [finitePlaceEquiv_harrisPlace_conjugatedBase (E := E)]
  change HasEulerPolynomialAt (isolatedCohomology cohomology T hT N) v.val _
  have hdeg : 0 < P.natDegree := by
    rw [hP.monic_and_natDegree.2, KottwitzDual.kottwitzDim]
    refine Finset.prod_pos fun τ _ => Nat.choose_pos ?_
    exact Nat.le_of_add_left_le
      (KottwitzDual.cmHodge_add hΦ C.hodgeFunction
        (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) τ).le
  have hVunr (i : degrees) : GaloisRepresentation.IsUnramifiedAt (cohomology i) v.val := by
    let b := chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v.val)
    have htriv := isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q (rationalPrimePlace ℓ) ρ
      existence geometry hRigid lamAbove i.val
    have hu := isUnramifiedAlong_towerExtendScalarsFixedVectors Klam (hH := htriv)
      b (hcomparison i.val).1 U'
      (hunram (rationalPrimePlace p) hpGeo v (rationalPrimePlace ℓ) lamAbove hℓp i.val)
    have huB := isUnramifiedAlong_fixedVectors_extendScalars B (Y i.val) J.subgroup hu
    exact (hasEulerPolynomialAt_continuousOrbitsObjects_of_isUnramifiedAlong _ _ _ huB).1
  let : Algebra Klam ℂ := ι.toAlgebra
  have hι : ιℓ.symm.toRingHom.comp (algebraMap Klam B) = algebraMap Klam ℂ := rfl
  have hVpure (i : degrees) (z : ℂ)
      (hz : z ∈ ((characteristicPolynomial (cohomology i) γ).map ιℓ.symm.toRingHom).roots) :
      IsWeilNumber (residueCardinality v.val) ((i.val : ℤ) + weight) z := by
    change z ∈ ((fixedGroupOperator (YB i.val) J.subgroup γ).charpoly.map
      ιℓ.symm.toRingHom).roots at hz
    rw [charpoly_fixedGroupOperator_baseChange (M := B) (Y i.val) J.subgroup γ,
      Polynomial.map_map, hι, ← LinearMap.charpoly_baseChange] at hz
    have heig := (Module.End.hasEigenvalue_iff_isRoot_charpoly
      (LinearMap.baseChange ℂ (fixedGroupOperator (Y i.val) J.subgroup γ)) z).mpr
        (isRoot_of_mem_roots hz)
    exact hpure p hpPurity hunr θ (rationalPrimePlace ℓ) lamAbove hℓp ι i.val z heig
  apply isolatedCohomology_hasEulerPolynomialAt cohomology T hT hbounded ιℓ.symm j
    v.val P weight hN ha hP.monic_and_natDegree.1 hP.eval_zero_ne_zero hdeg hVunr hVpure
  intro k hk m hlow hhigh
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le dim) hlow
  have hconj := KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C
  obtain ⟨test, ⟨bc⟩⟩ := sphericalBaseChangeExistence D.toSecondKindInvolution (r + 1)
    hΦ (Nat.succ_pos r) p hunr ch (θ.comp (starRingEnd ℂ)) C.hodgeFunction hconj k hk
  have hbc := hmatching E F A D.toSecondKindInvolution (r + 1) Φ hΦ C.hodgeFunction
    p ch (by trivial) (θ.comp (starRingEnd ℂ)) k hk test bc
  have hsatake : j (sphericalHeckeTrace πp.representation bc.fj) = rootPowerSum (P.map j) k := by
    have hP' : KottwitzDual.IsKottwitzFramePolynomial (θ.comp (starRingEnd ℂ))
        hΦ C.hodgeFunction hconj ch πp sq P := by
      rw [hθ]
      exact hP
    obtain ⟨ξ, t, hξ, ht, hmap⟩ := hP'
    obtain ⟨factor⟩ := hfactor
    have hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥ := by
      obtain ⟨x, hx, hfixedX⟩ := hfixed
      exact (Submodule.ne_bot_iff _).2 ⟨x, fun g => hfixedX g g.property, hx⟩
    have hadmp := isAdmissible_localComponent D U πf hadm hfix hsplit πp πaway factor
    have hSat := sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf
      hΦ bc hconj hunr πp hadmp ξ hξ sq t ht
    rw [← hmap] at hSat
    let lift : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
    let jbar : AlgebraicClosure K →+* ℂ := lift.toRingHom
    have hjbar : jbar.comp (algebraMap K (AlgebraicClosure K)) = j :=
      RingHom.ext fun x => lift.commutes x
    have hSplit : (P.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
    have hsum : rootPowerSum (P.map j) k =
        jbar (rootPowerSum (P.map (algebraMap K (AlgebraicClosure K))) k) := by
      rw [← hjbar, ← Polynomial.map_map]
      simp only [rootPowerSum, hSplit.roots_map jbar, map_multiset_sum,
        Multiset.map_map, Function.comp_def, map_pow]
    rw [hsum, ← hSat]
    exact (RingHom.congr_fun hjbar _).symm
  let autoCohom (i : degrees) (χ₀ : KottwitzReal.positiveRealScalars →* ℂˣ) :=
    D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ₀
      (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i.val
  let autoTrace (i : degrees) (s : Finset G) (c : G → ℂ) :=
    LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit' s c bc.fj (autoCohom i))
  let traceB (i : degrees) (g : G) :=
    LinearMap.trace B (cohomology i).val
      (fixedHeckeAction (YB i.val) J.subgroup (doubleCoset J g) *
        fixedGroupOperator (YB i.val) J.subgroup (γ ^ k))
  have hsingle (g : G) (hg : g ∈ supports m) (hg0 : coeffs m g ≠ 0) :
      (N : ℂ) * ιℓ.symm (∑ i, (-1 : B) ^ i.val * traceB i g) =
        (hasseCard : ℂ) * ∑ i, (-1 : ℂ) ^ i.val * autoTrace i {g} (fun _ => 1) := by
    let x : testIndices := ⟨⟨m, g⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow, hhigh⟩, hg⟩, hg0⟩⟩
    have hpx : p ∉ Strace x := fun hpMem =>
      hpTrace (Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, hpMem⟩)
    have heq := hStrace x p hpx hunr ch Kaway' hsplit' θ k hk test bc hbc
      (rationalPrimePlace ℓ) lamAbove hℓp ι χ μ₁ mInf fInf N hχ hmInf hN hvalues hInfTrace
    let traceAtCompletion (i : degrees) :=
      cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q ρ existence geometry hRigid U' (rationalPrimePlace ℓ) lamAbove
        i.val {g} (fun _ => (1 : K)) (γ ^ k)
    have hTraceCompletion (i : degrees) : ιℓ.symm (traceB i g) = ι (traceAtCompletion i) := by
      have hB := trace_fixedHeckeGroupOperator_baseChange (M := B) (Y i.val) J.subgroup
        (doubleCoset J g) (γ ^ k)
      rw [changeCoefficientRing_doubleCoset] at hB
      rw [show traceB i g = _ from hB]
      change ι _ = ι _
      apply congrArg ι
      unfold traceAtCompletion cmHarrisTowerFixedHeckeGaloisTrace
      rw [show levelHeckeCombination J Klam {g} (fun _ => (1 : K)) = doubleCoset J g by
        simp [levelHeckeCombination]]
      rfl
    have hsum : ιℓ.symm (∑ i, (-1 : B) ^ i.val * traceB i g) =
        ι (∑ i, (-1 : Klam) ^ i.val * traceAtCompletion i) := by
      simp only [map_sum, map_mul, map_pow, map_neg, map_one, hTraceCompletion]
    rw [hsum]
    dsimp only [x] at heq
    let autoTraceK (i : degrees) :=
      LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit' {g}
        (fun _ => (1 : K)) bc.fj (autoCohom i))
    have hAuto (i : degrees) : autoTraceK i = autoTrace i {g} (fun _ => 1) := by
      unfold autoTraceK autoTrace quotientDirectSumHeckeLocalOperator heckeLocalOperator
      simp only [levelHeckeCombination, Finset.sum_singleton, map_one, one_smul]
    have heq' : (N : ℂ) * ι (∑ i, (-1 : Klam) ^ i.val * traceAtCompletion i) =
        (hasseCard : ℂ) * ∑ i, (-1 : ℂ) ^ i.val * autoTraceK i := by
      refine Eq.trans ?_ (heq.trans ?_)
      · rfl
      · rfl
    simpa only [hAuto] using heq'
  have expandAuto (i : degrees) :
      autoTrace i (supports m) (coeffs m) =
        ∑ g ∈ supports m, coeffs m g * autoTrace i {g} (fun _ => 1) := by
    exact trace_quotientDirectSumHeckeLocalOperator_singletons hsplit'
      (supports m) (coeffs m) bc.fj (autoCohom i)
  let : Algebra ℂ B := ιℓ.toRingHom.toAlgebra
  have hTpow (i : degrees) : (T i) ^ m =
      fixedHeckeAction (YB i.val) J.subgroup
        (levelHeckeCombination J B (supports m) (ιℓ.toRingHom ∘ coeffs m)) := by
    change (fixedHeckeAction (YB i.val) J.subgroup
      (changeCoefficientRing J.subgroup ιℓ.toRingHom H₁)) ^ m = _
    rw [← map_pow, ← map_pow, ← hpowers m hm, changeCoefficientRing_levelHeckeCombination]
  have expandGalois (i : degrees) :
      LinearMap.trace B (cohomology i).val
        ((T i) ^ m * ((cohomology i).val.representation γ) ^ k) =
          ∑ g ∈ supports m, algebraMap ℂ B (coeffs m g) * traceB i g := by
    rw [hTpow i, ← map_pow]
    change LinearMap.trace B (fixedVectors (YB i.val).V.representation J.subgroup)
      (fixedHeckeAction (YB i.val) J.subgroup (levelHeckeCombination J B (supports m) (coeffs m)) *
        fixedGroupOperator (YB i.val) J.subgroup (γ ^ k)) = _
    exact trace_levelHeckeCombination J (supports m) (coeffs m)
      (fixedGroupOperator (YB i.val) J.subgroup (γ ^ k))
  have sumGalois :
      ιℓ.symm (∑ i, (-1 : B) ^ i.val * LinearMap.trace B (cohomology i).val
        ((T i) ^ m * ((cohomology i).val.representation γ) ^ k)) =
      ∑ g ∈ supports m, coeffs m g * ιℓ.symm (∑ i, (-1 : B) ^ i.val * traceB i g) := by
    have halg (z : ℂ) : ιℓ.symm (algebraMap ℂ B z) = z := ιℓ.symm_apply_apply z
    simp only [expandGalois, map_sum, map_mul, map_pow, map_neg, map_one, halg]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm ((-1 : ℂ) ^ _) (coeffs m _)]
  have sumAuto :
      (∑ i, (-1 : ℂ) ^ i.val * autoTrace i (supports m) (coeffs m)) =
      ∑ g ∈ supports m, coeffs m g * ∑ i, (-1 : ℂ) ^ i.val * autoTrace i {g} (fun _ => 1) := by
    simp_rw [expandAuto, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm ((-1 : ℂ) ^ _) (coeffs m _)]
  change (N : ℂ) * ιℓ.symm (∑ i, (-1 : B) ^ i.val * LinearMap.trace B (cohomology i).val
    ((T i) ^ m * ((cohomology i).val.representation γ) ^ k)) = _
  rw [sumGalois, Finset.mul_sum]
  calc
    _ = (hasseCard : ℂ) * ∑ i, (-1 : ℂ) ^ i.val * autoTrace i (supports m) (coeffs m) := by
      rw [sumAuto, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      by_cases hg0 : coeffs m g = 0
      · simp [hg0]
      rw [mul_left_comm (N : ℂ) (coeffs m g), hsingle g hg hg0,
        mul_left_comm (coeffs m g) (hasseCard : ℂ)]
    _ = _ := by
      have hauto := hisolatedTrace m hm p hpIsolation hunr ch Kaway' hsplit' πp πaway hfactor bc.fj
      change (∑ i, (-1 : ℂ) ^ i.val * autoTrace i (supports m) (coeffs m)) =
        (-1 : ℂ) ^ r * (e : ℂ) * j (sphericalHeckeTrace πp.representation bc.fj) at hauto
      rw [hauto, hsatake]
      push_cast [a]
      ring

end GeometricInputs

/-- Instantiate the geometric inputs on a division datum with the regular Lefschetz real test. -/
theorem harrisCohomologicalTransferGalois_of_representability
    (hRepresentability : DivisionCMRepresentabilityEveryDatumStatement)
    (htrace : CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR})
    (hpurity : CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR})
    (hisolation : CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement)
    (hReal : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
      (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
      letI : Algebra K ℂ := j.toAlgebra
      KottwitzReal.IsIrreducibleCoefficient D ρ →
        KottwitzReal.HasRegularLefschetzRealInput D C ρ)
    (hmatching : KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0})
    (hbounded : Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0})
    (hnormalize : HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0}) :
    HarrisCohomologicalTransferGaloisStatement.{uV} D C := by
  intro _ hdiv
  have q := hRepresentability D C pullbackTensorComparisonIsIso pullbackTensorComposition
    pullbackTensorUnitCoherence explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison
    pullbackTensorSymmetry picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
    dualAbelianBaseChangeNaturality polarizationBaseChange relativeFiniteWeilTransition
    rationalProfiniteIntegerAdeleComparison torsionFiniteEtale hdiv
  have hRigid := CMSmallLevelRigidityStatement.rigid D C
    pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
    explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
    picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
    relativeFiniteWeilTransition rationalProfiniteIntegerAdeleComparison torsionFiniteEtale
    (cmSmallLevelRigidity D C pullbackTensorComparisonIsIso pullbackTensorComposition
      pullbackTensorUnitCoherence explicitPullbackTensorAssociativity
      tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry picardZeroPullback
      mumfordBundlePicardZero picardZeroUniversalBaseChange relativeFiniteWeilTransition
      rationalProfiniteIntegerAdeleComparison torsionFiniteEtale)
  exact harrisCohomologicalTransferGalois_of_realInput D C
    pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
    explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
    picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
    dualAbelianBaseChangeNaturality polarizationBaseChange relativeFiniteWeilTransition
    rationalProfiniteIntegerAdeleComparison torsionFiniteEtale q relativeDualSchemeExistence
    relativeDualSchemeGeometry hRigid htrace hpurity hisolation hReal hmatching hbounded hnormalize hdiv

end Datum

/-- The regular packet tests provide the real input to the cohomological-transfer reduction. -/
theorem harrisCohomologicalTransferGaloisReduction :
    HarrisCohomologicalTransferGaloisReductionStatement.{wS, wR, uV} := by
  intro hRepresentability htrace hpurity hisolation hReal hmatching hbounded hnormalize
    E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ _ hdiv hsig
  refine harrisCohomologicalTransferGalois_of_representability D C hRepresentability
    htrace hpurity hisolation ?_ hmatching hbounded hnormalize hdiv hsig
  intro K _ _ j W _ _ _ ρ _ hirr
  let : Algebra K ℂ := j.toAlgebra
  exact KottwitzReal.regularLefschetzRealInput_of_regularTests D C ρ (hReal D C ρ) hirr

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
