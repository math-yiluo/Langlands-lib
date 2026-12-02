import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisReductionStatement
import Langlands.Galois.CoefficientIdentification
import Langlands.Galois.FinitePlaceResidueCharacteristic

/-! # The right-frame reduction of the middle-degree Galois representation -/

noncomputable section

universe wS wR uV

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Filter
open scoped NumberField TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.GaloisRepresentation

private theorem natCast_residueCharacteristic_mem {K : Type} [Field K] [NumberField K]
    (w : Global.FinitePlace K) : (residueCharacteristic w : 𝓞 K) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 K ⧸ w.asIdeal) (residueCharacteristic w)

/-- Every place above `p` can be induced using the fixed complex embedding `ι`. -/
private theorem exists_harrisPlace_eq {K : Type} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (ι : K →+* ℂ) (w : Global.FinitePlace K)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    ∃ θ : ℂ →+* PadicAlgCl p, w = (harrisPlace p θ ι).1 := by
  let θ₀ := (padicAlgClComplexEquiv p).symm.toRingHom
  have hrange : w ∈ Set.range (harrisPrime p θ₀ (K := K)) := by
    rw [range_harrisPrime]
    exact hw
  obtain ⟨τ, hτ⟩ := hrange
  obtain ⟨e, he⟩ := exists_padicAlgClComplexEquiv_extending p (θ₀.comp τ) ι
  have hcomp (x : K) : e.symm.toRingHom (ι x) = θ₀ (τ x) := by
    change e.symm (ι x) = θ₀ (τ x)
    rw [← he x, RingEquiv.symm_apply_apply]
    rfl
  refine ⟨e.symm.toRingHom, hτ.symm.trans ?_⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  simp only [harrisPlace_val, harrisPrime_asIdeal]
  ext x
  simp only [mem_embeddingIdeal, harrisValuation_apply, hcomp]

private theorem eventually_residueCharacteristic_not_mem (K : Type) [Field K] [NumberField K]
    (bad : Finset ℕ) :
    ∀ᶠ w : Global.FinitePlace K in cofinite, residueCharacteristic w ∉ bad := by
  let primes : Set ℕ := {p | p ∈ bad ∧ p.Prime}
  have hprimes : primes.Finite := bad.finite_toSet.subset fun _ hp => hp.1
  have hfinite := hprimes.biUnion (t := fun p => {w : Global.FinitePlace K |
    residueCharacteristic w = p}) fun p hp => finite_setOf_residueCharacteristic_eq K hp.2.ne_zero
  refine eventually_cofinite.mpr (hfinite.subset ?_)
  intro w hw
  have hmem : residueCharacteristic w ∈ bad := by
    simpa only [Set.mem_ofPred_eq, not_not] using hw
  exact Set.mem_iUnion₂_of_mem ⟨hmem, CharP.prime_ringChar (𝓞 K ⧸ w.asIdeal)⟩ rfl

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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- The trace identity, regular vanishing, level comparisons, good primes and
arithmetic normalization give the middle-degree Galois representation. -/
theorem harrisMiddleDegreeGaloisReduction :
    HarrisMiddleDegreeGaloisReductionStatement.{wS, wR, uV} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid := by
  classical
  intro htrace hvan hlevel hgood hnormalize
    _ hdiv hn c K _ _ j V _ _ πf W _ _ _ ρ U htransfer derivedSheaves derivedModules
    hoccurs ℓ _ ιℓ
  obtain ⟨hadm, hirr, hρ, hreg, S₁, μ, s, hμ, hs, hmatch⟩ := htransfer
  obtain ⟨lam, f, hp, hf, he⟩ := exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm j
  have hcompat (x : K) : f (NumberField.FinitePlace.embedding lam x) = ιℓ (j x) := by
    apply ιℓ.symm.injective
    simpa only [RingEquiv.symm_apply_apply] using he x
  let lamAbove : FinitePlacesAbove K (rationalPrimePlace ℓ) :=
    ⟨lam, (liesOver_rationalPrimePlace_iff ℓ lam).mpr (hp ▸ natCast_residueCharacteristic_mem lam)⟩
  let := derivedSheaves (rationalPrimePlace ℓ)
  let := derivedModules (rationalPrimePlace ℓ)
  have hmiddle := cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity.{wS, wR}
    D C preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q ρ existence
    geometry hRigid U (htrace ρ U) (hvan ρ U)
  obtain ⟨a, hnonzero, S, hchart⟩ := hmiddle hdiv hn hρ hreg πf hadm hirr
  have hcomparisons (i : ℕ) := hlevel ρ U hdiv πf hadm (rationalPrimePlace ℓ) lamAbove i
  have hfix (i : ℕ) := (hcomparisons i).1
  have hcont := (hcomparisons r).2.1
  let := (hcomparisons r).2.2
  have ha : a ≠ 0 :=
    ((hnonzero (rationalPrimePlace ℓ) lamAbove).2 hfix).mpr
      (hoccurs (rationalPrimePlace ℓ) lamAbove (hfix r))
  have hapos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  let multiplicityRep : Objects.{0, 0, 0} F (FiniteCompletion K lam) :=
    cmHarrisLambdaHeckeMultiplicityObjects D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q (rationalPrimePlace ℓ) ρ existence
      geometry hRigid lamAbove r (FiniteCompletion K lam) continuous_id (hfix r) U hcont
      ((Module.End.baseChangeHom K (FiniteCompletion K lam) V).toMonoidHom.comp πf)
  obtain ⟨S₂, hcharts⟩ := hgood U πf hadm hirr
  refine ⟨a.natAbs, Exists.imp (fun _ hR => ⟨hapos, hR⟩) ?_⟩
  apply hnormalize F r c s hs K j μ hμ ℓ ιℓ lam f hf hcompat a.natAbs multiplicityRep hapos
  let bad : Finset ℕ := S ∪ (S₁ ∪ (S₂ ∪ {ℓ}))
  filter_upwards [eventually_residueCharacteristic_not_mem F bad] with w hw
  generalize hpchar : residueCharacteristic w = p at hw
  let : Fact p.Prime := ⟨hpchar ▸ CharP.prime_ringChar (𝓞 F ⧸ w.asIdeal)⟩
  have hpw : (p : 𝓞 F) ∈ w.asIdeal := hpchar ▸ natCast_residueCharacteristic_mem w
  simp only [bad, Finset.mem_union, Finset.mem_singleton, not_or] at hw
  obtain ⟨hpS, hpS₁, hpS₂, hpℓ⟩ := hw
  have hℓp : rationalPrimePlace ℓ ≠ rationalPrimePlace p := fun heq =>
    hpℓ (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective heq.symm))
  obtain ⟨hunr, ch, hlev, πp, hcomponent⟩ := hcharts p hpS₂
  obtain ⟨θ, hθ⟩ := exists_harrisPlace_eq p
    (harrisCMSection E (algebraMap L F) τ₀ C.distinguished) w hpw
  rw [hθ]
  intro hws
  obtain ⟨-, ⟨sq, P, hP⟩, hroots⟩ := hmatch p hpS₁ hunr ch hlev πp hcomponent θ hws
  have heuler := (hchart p hpS hunr ch hlev πp hcomponent ha).2
  exact ⟨P, hroots sq P hP,
    @heuler θ sq P hP (rationalPrimePlace ℓ) (derivedSheaves _) (derivedModules _)
      lamAbove hℓp hfix hcont (hcomparisons r).2.2⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
