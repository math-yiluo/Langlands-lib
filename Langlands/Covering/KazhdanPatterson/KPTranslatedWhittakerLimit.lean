import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerKFiniteUniformReduction
import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-! # Meromorphy and exceptional limits of Whittaker coefficients at arbitrary arguments -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

open private eq_of_kpContinuations exists_uniformDenominator_of_frechet
  regular_of_uniformDenominator exists_analyticAt_normalizingFraction
  isLocallyUniformHolomorphicAt_of_fraction from
  Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyProof

open Metric KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ gamma, kpNumberFieldAdelicProjection D (σ gamma) = AdelicGL.rational K r gamma)
  (ε : A →* ℂˣ)

/-- The properties used for integrating the series and its residue. -/
def HasKPExceptionalUniformBounds : Prop :=
  letI := D.adelicTopology
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ f ∈ S,
      (∀ ν ∈ U, Continuous (Eis ν f) ∧
        ∀ (gamma : RationalGL K r) (g : D.cocycle.Extension), Eis ν f (σ gamma * g) = Eis ν f g) ∧
      (∀ ν₀ ∈ U, IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀) ∧
      (∀ ν₀ : Fin r → ℂ, ∃ d : (Fin r → ℂ) → ℂ, AnalyticAt ℂ d ν₀ ∧ ¬ d =ᶠ[𝓝 ν₀] 0 ∧
        IsLocallyUniformHolomorphicAt (fun ν g => d ν * Eis ν f g) U ν₀) ∧
      (IsKPAdelicExceptionalCharacter D c ω →
        ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
          IsKPExceptionalResidue D S Λ Eis U θ →
        IsLocallyUniformHolomorphicAt
          (fun ν g => (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ * Eis ν f g)
          {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} 0)

/- The given exceptional limit suffices for uniformity at zero. -/
set_option maxHeartbeats 1800000 in
theorem kpExceptionalUniformBounds :
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    HasKPExceptionalUniformBounds
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε := by
  have hCover : KPCoverEisensteinInstanceStatement.{u} :=
    kpCoverEisensteinInstance_of_cover coverEisensteinTheorem
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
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
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  obtain ⟨haar, hhaar⟩ := exists_isCovolumeOneAdeleHaar K
  intro ω l hω hl χ hχ Λ hΛ
  dsimp only
  intro Eis U hEis hmer f hf
  obtain ⟨Ψ, hΨcont, hΨFr⟩ :=
    (hCover K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε haar hε hhaar).1
      ρ₁ hN hρ₁ hsmooth hcalc ω l hω hl f hf.1 hf.2
  have hdata (t₀ : Fin r → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => Ψ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hΨFr t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM hsmooth hcalc ρ₁ (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hρ₁ R L) (fun t ht g => ?_) ht₀
    rw [Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply, (hF'eq t ht).1]
  obtain ⟨V, hΨmer⟩ := exists_isMeromorphicOn_of_local hdata
  have hmerf := hmer f hf
  have hUo : IsOpen U := (hmerf 1).1
  have hUd : Dense U := (hmerf 1).2.1
  have hΦc (g : D.cocycle.Extension) : ContinuousOn (fun ν => Eis ν f g) U :=
    ((isMeromorphicOn_iff.mp (hmerf g)).2.2.1).continuousOn
  have heq := eq_of_kpContinuations (fun ν hν F hF => hEis ν hν f hf F hF) hΨcont hmerf hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hmerf
    (hΨmer 1).1 (hΨmer 1).2.1 heq hΨFr
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ U) :
      (Continuous (Eis ν₀ f) ∧ IsLeftInvariantUnder (kpCoverRationalLift D σ).range (Eis ν₀ f)) ∧
        IsLocallyUniformHolomorphicAt (fun ν => Eis ν f) U ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hUo hUd hν₀ ha hane hΦc hH hbound hprop hnum
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ :=
    fun i j hij => (hΛ i j hij).1
  refine ⟨?_, fun ν₀ hν₀ => (hreg ν₀ hν₀).2, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hc, hi⟩ := (hreg ν hν).1
    rw [range_kpCoverRationalLift] at hi
    exact ⟨hc, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
  · intro ν₀
    obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
    exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩
  · intro hexc θ hθ
    let D₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}
    let c₀ (ν : Fin r → ℂ) := (∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
      Λ x.1 x.2 (n * (ν x.1 - ν x.2)))⁻¹
    have hD₀o : IsOpen D₀ := by
      have h := isOpen_setOf_forall_analyticAt_affine n 0 Λ
      simp only [zero_add] at h
      exact hUo.inter h
    have hD₀d : Dense D₀ := by
      have h := dense_setOf_forall_analyticAt_affine n 0 hΛm
      simp only [zero_add] at h
      exact hUd.inter_of_isOpen_left h hUo
    obtain ⟨a, -, hane, W, hWo, h0W, ha, H, hH, hbound, -, hnum⟩ := hloc 0
    obtain ⟨C, hC, hCe⟩ := hexc.exists_analyticAt_normalizingFactor hl hχ hΛ
    have hfrac : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        ν ∈ D₀ → (1 : ℂ) ≠ 0 ∧ 1 * c₀ ν = C ν := by
      filter_upwards [hCe] with ν hν hνD
      exact ⟨one_ne_zero, by rw [one_mul]; exact (hν hνD.2).symm⟩
    have hpoint (g : D.cocycle.Extension) :
        ∃ M : ℝ, ∀ᶠ ν in 𝓝[D₀] (0 : Fin r → ℂ), ‖c₀ ν * Eis ν f g‖ ≤ M := by
      have hbd := (tendsto_order.mp (hθ f hf g).norm).2 (‖θ f g‖ + 1) (by linarith)
      exact ⟨‖θ f g‖ + 1, hbd.mono fun _ h => h.le⟩
    exact isLocallyUniformHolomorphicAt_of_fraction hWo h0W hD₀o hD₀d (fun _ h => h.1)
      ha hane hΦc hH hbound hnum hC analyticAt_const hfrac hpoint

set_option maxHeartbeats 1600000 in
/-- The coefficient at any evaluation point has the same normalizing limit. -/
theorem translatedWhittakerLimit [CompactSpace (AdeleQuotient K)]
    (huni : HasKPExceptionalUniformBounds D c hOpen hπ hA σ hσ ε) :
  letI := D.adelicTopology
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    let S := {f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω |
      IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f}
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ (ψ : AddChar (Adeles K) Circle), Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) →
    ∀ f ∈ S, IsKPAdelicExceptionalCharacter D c ω →
    ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D S Λ Eis U θ →
    ∀ t : D.cocycle.Extension,
    let W := borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => W (Eis ν f) t) U ∧
      θ f ∈ continuousRationalInvariantFunctions σ ∧
      Tendsto (fun ν => (∏ x ∈ Finset.univ.filter (fun x : Fin r × Fin r => x.1 < x.2),
              Λ x.1 x.2 (n * (ν x.1 - ν x.2)))⁻¹ * W (Eis ν f) t)
        (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}] 0)
        (𝓝 (W (θ f) t)) := by
  intro ω l hω hl χ hχ Λ hΛ
  dsimp only
  intro Eis U hEis hmer ψ hψ hψK f hf hexc θ hθ t
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  have hWLC : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨haar₀, hhaar₀⟩ := exists_isCovolumeOneAdeleHaar K
  obtain ⟨ha, hb, hc', he⟩ := huni ω l hω hl χ hχ Λ hΛ Eis U hEis hmer f hf
  have hmer1 := hmer f hf 1
  have hUo : IsOpen U := hmer1.1
  have hUd : Dense U := hmer1.2.1
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  -- The Whittaker coefficient of a continuous invariant function is its domain integral.
  have hW : ∀ φ : D.cocycle.Extension → ℂ, Continuous φ →
      (∀ (gamma : RationalGL K r) (g : D.cocycle.Extension), φ (σ gamma * g) = φ g) →
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ t =
        borelWhittakerDomainIntegral L ψ haar₀ φ t := by
    intro φ hφc hφi
    exact borelWhittakerCoefficient_eq_patternIntegral _ L ψ hψ hψK φ haar₀ hhaar₀ hLc hφc hL
      hLrat (fun x g => by rw [hLrat]; exact hφi _ g) t
  have hWE : ∀ ν ∈ U,
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f) t =
        borelWhittakerDomainIntegral L ψ haar₀ (Eis ν f) t :=
    fun ν hν => hW _ (ha ν hν).1 (ha ν hν).2
  -- The domains of the normalized identities are dense.
  have hD0 : Dense {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
    have h := hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 0 hΛm) hUo
    simp only [zero_add] at h
    exact h
  refine ⟨?_, ?_⟩
  · -- Continuation: holomorphy on `U` and local denominators.
    rw [isMeromorphicOn_iff]
    refine ⟨hUo, hUd, ?_, ?_⟩
    · intro ν₀ hν₀
      obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ haar₀ hhaar₀ (hb ν₀ hν₀) hUd
          (fun ν hν => (ha ν hν).1) t
      refine (DifferentiableAt.congr_of_eventuallyEq
        (hdiff.differentiableAt (hWo.mem_nhds hν₀W)) ?_).differentiableWithinAt
      filter_upwards [inter_mem (hWo.mem_nhds hν₀W) (hUo.mem_nhds hν₀)] with ν hν
      rw [hWE ν hν.2, heqH ν hν]
    · intro s₀
      obtain ⟨d, hda, hdne, hunif⟩ := hc' s₀
      obtain ⟨W, hWo, hs₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ haar₀ hhaar₀ hunif hUd
          (fun ν hν => continuous_const.mul (ha ν hν).1) t
      obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (hWo.mem_nhds hs₀W) hda.eventually_analyticAt)
      refine ⟨ball s₀ ε₁, isOpen_ball, (convex_ball s₀ ε₁).isConnected (nonempty_ball.2 hε₁),
        mem_ball_self hε₁, d, fun ν => borelWhittakerDomainIntegral L ψ haar₀ (H ν) t, ?_, ?_,
        hdiff.mono fun z hz => (hball hz).1, ?_⟩
      · intro z hz
        exact (hball hz).2.differentiableAt.differentiableWithinAt
      · by_contra hcon
        apply hdne
        filter_upwards [ball_mem_nhds s₀ hε₁] with z hz
        by_contra h
        exact hcon ⟨z, hz, h⟩
      · intro z hz
        rw [hWE z hz.1, ← borelWhittakerDomainIntegral_const_mul,
          heqH z ⟨(hball hz.2).1, hz.1⟩]
  · obtain ⟨W, hWo, h0W, H, heqH, hdiff, hHd, hHb⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ haar₀ hhaar₀ (he hexc θ hθ) hD0
        (fun ν hν => continuous_const.mul (ha ν hν.1).1) t
    have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm hUd
    set S₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} with hS₀
    have hevW : ∀ᶠ ν in 𝓝[S₀] (0 : Fin r → ℂ), ν ∈ W ∩ S₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin S₀ (hWo.mem_nhds h0W))
        (fun ν hν => ⟨hν.2, hν.1⟩)
    have hc0 : ∀ x, Tendsto (fun ν => H ν x) (𝓝[S₀] 0) (𝓝 (H 0 x)) := fun x =>
      ((hHd x).continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hθH : θ f = H 0 := by
      funext g
      refine tendsto_nhds_unique (hθ f hf g) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      exact (congrFun (heqH ν hν) g).symm
    have hcl : (0 : Fin r → ℂ) ∈ closure (W ∩ S₀) := by
      rw [mem_closure_iff_nhdsWithin_neBot,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W))]
      exact hne
    have hH0c : Continuous (H 0) :=
      continuous_of_locallyUniform hWo h0W hHd hHb (S := W ∩ S₀)
        (fun ν hν => by rw [← heqH ν hν]; exact continuous_const.mul (ha ν hν.2.1).1) hcl
    have hH0i : ∀ (gamma : RationalGL K r) (g : D.cocycle.Extension), H 0 (σ gamma * g) = H 0 g := by
      intro gamma g
      refine tendsto_nhds_unique (hc0 (σ gamma * g)) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      rw [← heqH ν hν]
      simp only [(ha ν hν.2.1).2]
    have hWθ : borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (θ f) t = borelWhittakerDomainIntegral L ψ haar₀ (H 0) t := by
      rw [hθH]
      exact hW _ hH0c hH0i
    refine ⟨hθH.symm ▸ (show H 0 ∈ continuousRationalInvariantFunctions σ from ⟨hH0c, hH0i⟩), ?_⟩
    rw [hWθ]
    have hI : Tendsto (fun ν => borelWhittakerDomainIntegral L ψ haar₀ (H ν) t)
        (𝓝 (0 : Fin r → ℂ)) (𝓝 (borelWhittakerDomainIntegral L ψ haar₀ (H 0) t)) :=
      (hdiff.continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto
    refine (hI.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hevW] with ν hν
    rw [hWE ν hν.2.1, ← heqH ν hν, borelWhittakerDomainIntegral_const_mul]

end Properties

end Langlands.KazhdanPatterson
