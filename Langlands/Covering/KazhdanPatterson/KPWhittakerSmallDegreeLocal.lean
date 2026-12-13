import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaPartA
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerUniquenessProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCases
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceField
import Langlands.Covering.KazhdanPatterson.KPQuadraticExceptionalWhittakerUpperBoundStatement

/-! # Tame orbit count and local Whittaker bounds in small degree -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.GeneralLinear.Iwasawa
open scoped Manifold TensorProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
  (hexc : IsKPAdelicExceptionalCharacter D₀ c ω)

set_option hygiene false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "σᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
set_option hygiene false in
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option hygiene false in
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v ε hε
set_option hygiene false in
local notation "hₙ" => kpFinitePlace_natCast_ne_zero v

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

include hOpen hπ hcoeff hexc in
/-- The tame rank-one hypothesis determines the combinatorial count, even if the
finite set under consideration contains no tame place. -/
theorem kpFreeDotOrbitImageCount_eq_one_of_tame_rank
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1) :
    kpFreeDotOrbitImageCount (r + 1) n c = 1 := by
  obtain ⟨v, hv⟩ := exists_adicAbv_natCast_eq_one (K := K) n
  let R := Classical.choice (nonempty_kpFinitePlaceRealization_of_irreducible
    (h := kpFinitePlaceIrreducibleRealization_of_exceptional hζ c hc ρ hJ s hs ε hε hOpen hcoeff
      ω hω.1 hω.2.1 hexc v (hπ (.inl v))))
  let ψ : UnitaryAdditiveCharacter Fᵥ := kpFiniteLocalAdditiveCharacter Ψ hdiag v
  have hone : Module.rank ℂ (kpWhittakerFunctionals σᵥ R.Dv hₙ ψ R.rep) = 1 := by
    have h := hb v hv R.Dv R.isHomeomorph R.P R.centralCharacter_eq R.g R.hg R.μ
      R.isHaarMeasure (by with_reducible_and_instances exact R.I)
      (by with_reducible_and_instances exact R.hasIntegral) ψ
    unfold KPFinitePlaceRealization.rep
    with_reducible_and_instances exact h
  have hunit : LocalField.residueNormalizedAbsoluteValue Fᵥ (n : Fᵥ) = 1 := by
    rw [KPRankTwoGaussExpansion.residueAbs_eq_norm v, ← map_natCast (algebraMap K Fᵥ) n,
      KTheory.norm_algebraMap_finitePlaceCompletion, hv]
  have hσ : ∀ t u : Fin (r + 1) → Fᵥˣ,
      σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hP := kpExceptionalLocalComponent K n hζ (r + 1) c hc ρ J hJ s hs hcoeff ω hexc v
    R.P.centralCharacter R.centralCharacter_eq hσ
  have hdim : KPExceptionalWhittakerDimensionAtCover σᵥ Hᵥ c hₙ
      (kpFinitePlace_rootsOfUnity_pow v) hσ :=
    kpExceptionalWhittakerDimension Fᵥ r n (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      hₙ Hᵥ (Or.inr (by
        unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
        with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) hunit hσ
  unfold KPExceptionalWhittakerDimensionAtCover at hdim
  have hrank : Module.rank ℂ (kpWhittakerFunctionals σᵥ R.Dv hₙ ψ R.rep) =
      kpFreeDotOrbitImageCount (r + 1) n c := by
    unfold KPFinitePlaceRealization.rep
    with_reducible_and_instances
      exact hdim R.Dv εᵥ R.P hP R.g R.hg R.μ R.isHaarMeasure R.I R.hasIntegral ψ
  exact_mod_cast hrank.symm.trans hone

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff hexc in
/-- The local rank in matrix size one follows from the count without tameness. -/
theorem kpFinitePlaceWhittakerRank_eq_one_of_rankZero (hr : r = 0)
    (hN : kpFreeDotOrbitImageCount (r + 1) n c = 1) (v : HeightOneSpectrum (𝓞 K)) :
    KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1) := by
  subst r
  intro D _ P hchar g hg _ μ hμ I hI ψ
  have hσ : ∀ t u : Fin (0 + 1) → Fᵥˣ,
      σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hP := kpExceptionalLocalComponent K n hζ (0 + 1) c hc ρ J hJ s hs hcoeff ω hexc v
    P.centralCharacter hchar hσ
  have hex : KPExceptionalWhittakerExistenceAtCover σᵥ Hᵥ c hₙ
      (kpFinitePlace_rootsOfUnity_pow v) hσ :=
    kpExceptionalWhittakerExistenceAtCover_rankZero
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hₙ (Or.inr (by
        unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
        with_reducible_and_instances rfl)) hσ
  unfold KPExceptionalWhittakerExistenceAtCover at hex
  with_reducible_and_instances exact (hex D εᵥ P hP g hg μ hμ I hI ψ).2 hN

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff hexc in
/-- Transfer the dyadic bound to a finite place in the double cover of `GL₂`. -/
theorem kpFinitePlaceWhittakerRank_le_one_of_quadratic
    (hquad : KPQuadraticExceptionalWhittakerUpperBoundStatement.{u})
    (hr : r = 1) (hn : n = 2) (v : HeightOneSpectrum (𝓞 K))
    (hv : HeightOneSpectrum.adicAbv K v (n : K) ≠ 1) :
    KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· ≤ 1) := by
  subst r n
  intro D _ P hchar g hg _ μ hμ I hI ψ
  have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K Fᵥ).injective
  have hwild : LocalField.residueNormalizedAbsoluteValue Fᵥ (2 : Fᵥ) ≠ 1 := by
    rw [KPRankTwoGaussExpansion.residueAbs_eq_norm v]
    simpa only [map_natCast, Nat.cast_ofNat, map_ofNat] using
      (show ‖algebraMap K Fᵥ ((2 : ℕ) : K)‖ ≠ 1 by
        rw [KTheory.norm_algebraMap_finitePlaceCompletion]; exact hv)
  have hσ : ∀ t u : Fin (1 + 1) → Fᵥˣ,
      σᵥ (diagonalUnits t, diagonalUnits u) = torusPairing Hᵥ c t u :=
    WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
  have hP := kpExceptionalLocalComponent K 2 hζ (1 + 1) c hc ρ J hJ s hs hcoeff ω hexc v
    P.centralCharacter hchar hσ
  have hup : KPQuadraticExceptionalWhittakerUpperBoundAtCover σᵥ Hᵥ c hₙ
      (kpFinitePlace_rootsOfUnity_pow v) hσ :=
    hquad Fᵥ hwild (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hₙ Hᵥ (Or.inr (by
      unfold WeilHilbertSymbol.kpFinitePlaceHilbertPairing kpFinitePlaceArithmeticPairing
      with_reducible_and_instances rfl)) c (hc (.inl v))
      (kpFinitePlaceKernelCharacter hζ v ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) hσ
  unfold KPQuadraticExceptionalWhittakerUpperBoundAtCover at hup
  with_reducible_and_instances exact hup D εᵥ P hP g hg μ hμ I hI ψ

include hOpen hπ hcoeff hexc in
/-- For degree at most two, the tame rank hypothesis and the dyadic double-cover
bound imply the rank bound on every finite realization. -/
theorem rank_kpWhittakerFunctionals_le_one_of_smallDegree
    (hquad : KPQuadraticExceptionalWhittakerUpperBoundStatement.{u}) (hn : n ≤ 2)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
        KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1))
    (Ψ : UnitaryAdditiveCharacter (Adeles K)) (hdiag : ∀ k : K, Ψ (diagonal K k) = 1)
    (v : HeightOneSpectrum (𝓞 K)) (R : KPFinitePlaceRealization hζ c hc ρ hJ s hs ε hε ω v) :
    Module.rank ℂ (kpWhittakerFunctionals σᵥ R.Dv hₙ
      (kpFiniteLocalAdditiveCharacter Ψ hdiag v) R.rep) ≤ 1 := by
  have hle : KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· ≤ 1) := by
    by_cases heq : KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (· = 1)
    · intro D hD P hP g hg _ μ hμ I hI ψ
      exact (heq D hD P hP g hg μ hμ I hI ψ).le
    have hv := mt (hb v) heq
    have hN := kpFreeDotOrbitImageCount_eq_one_of_tame_rank hζ c hc ρ hJ s hs ε hε hOpen hπ σ
      hcoeff ω hexc hω hb Ψ hdiag
    have hr := mt (fun hr => kpFinitePlaceWhittakerRank_eq_one_of_rankZero hζ c hc ρ hJ s hs
      ε hε hcoeff ω hexc hr hN v) heq
    have hcases := (kpFreeDotOrbitImageCount_eq_one_iff (r + 1) n c (by omega)).mp hN
    exact kpFinitePlaceWhittakerRank_le_one_of_quadratic hζ c hc ρ hJ s hs ε hε hcoeff ω hexc
      hquad (by omega) (by omega) v hv
  have h := hle R.Dv R.isHomeomorph R.P R.centralCharacter_eq R.g R.hg R.μ
    R.isHaarMeasure (by with_reducible_and_instances exact R.I)
    (by with_reducible_and_instances exact R.hasIntegral) (kpFiniteLocalAdditiveCharacter Ψ hdiag v)
  unfold KPFinitePlaceRealization.rep
  with_reducible_and_instances exact h

end Langlands.KazhdanPatterson
