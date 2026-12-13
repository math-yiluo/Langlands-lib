import Langlands.Covering.KazhdanPatterson.KPCompactAverageContinuation
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationSingleSection
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Global.AdeleQuotientCompactProof

/-! # Integrals of continued Eisenstein series on compact parameter spaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open private exists_uniformDenominator_of_frechet from
  Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof

attribute [local instance] trivialCoefficientAction

universe u v w

variable {B : Type v} [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (measureB : Measure B) [IsFiniteMeasure measureB] (w : C(B, ℂ))

private theorem integral_eisenstein_eq_tsum {K : Type u} [Field K] [NumberField K] {r : ℕ}
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {σ : RationalGL K r →* E} {F : E → ℂ} (hF : Continuous F)
    (hb : HasSummableBorelMajorants σ F) (q : B → E) (hq : Continuous q) :
    (∫ k, w k * genuineEisensteinSeries σ (BlockShape.singletons r) F (q k) ∂measureB) =
      ∑' coset : RationalParabolicCosets K (BlockShape.singletons r),
        ∫ k, w k * F (σ (Quotient.out coset) * q k) ∂measureB := by
  obtain ⟨b, hb', hbq⟩ := hb _ (isCompact_range hq)
  let T (coset : RationalParabolicCosets K (BlockShape.singletons r)) (k : B) :=
    w k * F (σ (Quotient.out coset) * q k)
  have hi (coset) : Integrable (T coset) measureB :=
    (w.continuous.mul (hF.comp (continuous_const.mul hq))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : Integrable w measureB := w.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsum : Summable fun coset => ∫ k, ‖T coset k‖ ∂measureB := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun coset => ?_) (hb'.mul_left (∫ k, ‖w k‖ ∂measureB))
    rw [← integral_mul_const]
    refine integral_mono (hi coset).norm (hw.norm.mul_const _) (fun k => ?_)
    unfold T
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbq coset _ (mem_range_self k)) (norm_nonneg _)
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm hi hsum).symm
  apply integral_congr_ae
  filter_upwards with k
  unfold T genuineEisensteinSeries
  rw [tsum_mul_left]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ coset, kpNumberFieldAdelicProjection D (σ coset) = AdelicGL.rational K r coset)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "V" => (Fin r → ℂ)

set_option maxHeartbeats 480000 in
/-- The weighted integral of a single continued compact-finite section admits
both the expected expansion and the pointwise prescribed normalization. -/
theorem kpEisensteinProjectedContinuation
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : E → ℂ} (hf : f ∈ S)
    (hfin : IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f)
    {Φ : V → E → ℂ} {U : Set V}
    (hEis : ∀ ν : V, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ F : V → E → ℂ, IsFlatBorelFamily P f F → Φ ν = kpEisensteinSeries D σ (F ν))
    (hm : ∀ g, IsMeromorphicOn 𝓘(ℂ, V) (fun ν => Φ ν g) U)
    {ν₀ : V} {a : V → ℂ} (ha : AnalyticAt ℂ a ν₀)
    {N : E → ℂ} (hN : ∀ g, ∃ H : V → ℂ, AnalyticAt ℂ H ν₀ ∧ H ν₀ = N g ∧
      ∀ᶠ ν in 𝓝 ν₀, ν ∈ U → a ν * Φ ν g = H ν) :
    letI := D.adelicTopology
    Continuous N ∧ ∀ q : B → E, Continuous q →
      IsMeromorphicOn 𝓘(ℂ, V) (fun ν => ∫ k, w k * Φ ν (q k) ∂measureB) U ∧
      Tendsto (fun ν => a ν * ∫ k, w k * Φ ν (q k) ∂measureB) (𝓝[U] ν₀)
        (𝓝 (∫ k, w k * N (q k) ∂measureB)) ∧
      ∀ ν ∈ kpEisensteinConvergenceSet l,
        (∫ k, w k * Φ ν (q k) ∂measureB) = ∑' coset : RationalParabolicCosets K (BlockShape.singletons r),
          ∫ k, w k * flatBorelFamily P f ν (σ (Quotient.out coset) * q k) ∂measureB := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hproj : Continuous (kpCoverProjection D) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 (kpLinearScheme K r)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨m, ρ₁, hm₁, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  have hfr := isKPFrechetMeromorphic_of_compactFiniteSection K n r A D c hOpen hπ hA σ hσ
    ε ω l hω hl f hf hfin Φ U hEis hm ρ₁ hm₁ hρ₁ hsmooth hcalc
  have hloc := exists_uniformDenominator_of_frechet (Ψ := Φ) hproj hm (hm 1).1 (hm 1).2.1
    (fun _ _ _ => rfl) hfr
  obtain ⟨hc, -, hav⟩ := compactAverage_continuation measureB w hm hloc ha hN
  refine ⟨hc, fun q hq => ⟨(hav q hq).1, (hav q hq).2, fun ν hν => ?_⟩⟩
  rw [hEis ν hν _ (isFlatBorelFamily_flatBorelFamily P f)]
  have hb := hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hν
  have hfcont := ((mem_borelInducedFunctions P (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
    _ _ ω f).mp (Submodule.mem_inf.mp hf).1).1
  have hF := continuous_flatBorelFamily_apply (kpNumberFieldAdelicProjection_continuous D hOpen hπ) hfcont ν
  exact integral_eisenstein_eq_tsum measureB w hF hb q hq

end Langlands.KazhdanPatterson
