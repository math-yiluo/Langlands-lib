import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPResidueAverageIsotypy
import Langlands.Covering.KazhdanPatterson.BorelWhittakerCompactAverage
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerFromComponents
import Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPThetaResidueContinuityStatement
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentOfKFinite

/-! # Semilocal Whittaker factorization from compact-finite data and continuity -/
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Covering Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open scoped Manifold Topology CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights

open private weight_finite_span residue_span_eq_range from
  Langlands.Covering.KazhdanPatterson.KPResidueAverageIsotypy

universe u

section Residue
universe w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "p" => kpNumberFieldAdelicProjection D
local notation "𝒮" => kpEisensteinSections D c σ hOpen hπ hA hσ ω
local notation "𝒮₀" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω

set_option maxHeartbeats 2200000 in
private theorem with_residue_averages [Finite A] (hr : 0 < r)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝒮, ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (θ : (E → ℂ) → E → ℂ) (hθ : IsKPExceptionalResidue D 𝒮 Λ Eis U θ)
    {P : Prop}
    (step : letI := D.adelic_isTopologicalGroup hOpen;
      ∀ B : Subgroup E, B ≤ infiniteCompactPreimage p →
      ∀ [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
        (m : Measure B) [IsFiniteMeasure m] [m.IsHaarMeasure] [m.InnerRegularCompactLTTop],
      (∀ a ∈ finiteWeights, ∀ x ∈ Submodule.span ℂ (θ '' (𝒮 : Set _)),
        coverRightCompactKernelAverage B m a x ∈ Submodule.span ℂ (θ '' (𝒮₀ : Set _))) → P) : P := by
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  have hlin := hθ.map_add_smul D c hOpen hπ hA σ hσ ω hω hl hdom hmer hΛ
  have hw := residue_span_eq_range 𝒮 θ hlin.1 hlin.2
  have hsmooth := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  let : Smooth (kpLinearScheme K r).X.hom := hsmooth.smooth
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hstd : GroupScheme.IsClosedSubgroup
      (GroupScheme.MatrixRepresentation.standard (Fin r) (CommRingCat.of K)) := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  have : T2Space D.cocycle.Extension := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let Kinf := kpArchimedeanCompact K r
  let B := infiniteSubgroupPreimage (kpCoverProjection D) Kinf
  have hB_eq : B = infiniteCompactPreimage (kpNumberFieldAdelicProjection D) := by
    change infiniteSubgroupPreimage (kpCoverProjection D) (kpArchimedeanCompact K r) = _
    unfold kpArchimedeanCompact
    rw [infiniteSubgroupPreimage_generalLinear, generalLinearMatrixProjection_kpCoverProjection]
    rfl
  have hBc : IsCompact (B : Set D.cocycle.Extension) := by
    rw [hB_eq]
    exact (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
      ((isCompact_standardInfiniteCompact K r).image (AdelicGL.ofInfinite K r).continuous)
  have hB (k : B) : (kpNumberFieldAdelicProjection D) k ∈ standardCompact K r := by
    have hk : (k : D.cocycle.Extension) ∈ infiniteCompactPreimage (kpNumberFieldAdelicProjection D) := hB_eq ▸ k.property
    obtain ⟨k', hk', hkk'⟩ := hk
    rw [← hkk']
    change (AdelicGL.ofInfinite K r) k' ∈ standardCompact K r
    apply (mem_standardCompact_iff K r _).mpr
    exact ⟨by rw [AdelicGL.infinite_ofInfinite]; exact hk',
      by rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair]; exact one_mem _⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let m : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure m :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  have hav (f) (hf : f ∈ 𝒮) (a : C(B, ℂ)) :=
    kpExceptionalResidueCompactAverage D c hOpen hπ hA σ hσ B m hr hstd hsmooth hcalc hB hω hl Eis U
      (fun z hz v hv => hdom z hz v hv _ (isFlatBorelFamily_flatBorelFamily p v)) hmer Λ hΛ θ hθ f hf a
  apply step B hB_eq.le m
  intro a ha x hx
  obtain ⟨f, hf, rfl⟩ := hw x hx
  refine Submodule.subset_span ⟨_, ?_, (hav f hf a).2.2⟩
  apply (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).mpr
  exact ⟨(hav f hf a).1, InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage
    Kinf m a (⟨f, hf.1.1⟩ : C(E, ℂ)) (weight_finite_span a ha)⟩

end Residue

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory HarmonicAnalysis GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeFunctionalEquation
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold TensorProduct RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Cover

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
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D₀ (σ g) = AdelicGL.rational K (r + 1) g)

set_option hygiene false in
local notation "hA" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))

set_option hygiene false in
local notation "𝒰" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- The compact-finite common form works for smooth residues whenever they are continuous. -/
theorem kpThetaSemilocalWhittakerRankOneProperties_of_kFinite
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) [CompactSpace (AdeleQuotient K)]
    (hcont : KPThetaResidueContinuityProperties hζ c hc ρ hJ s hs ε hOpen hπ σ hσ)
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ) :
    KPThetaSemilocalWhittakerRankOneProperties hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ := by
  classical
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ hb S hS R ψ hψc hψK hψnt
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  have : T2Space (D₀).cocycle.Extension := (isFiniteCentralCovering_kpCoverProjection D₀ hOpen hπ).t2Space
  let W := Submodule.span ℂ (θ '' kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω)
  let W₀ := Submodule.span ℂ (θ '' (kpArchimedeanFiniteEisensteinSections D₀ σ c hOpen hπ hA hσ ω : Set _))
  have hle : W₀ ≤ W := Submodule.span_mono (Set.image_mono fun _ hf => hf.1)
  have hΛm : ∀ i j : Fin (r + 1), i < j → MeromorphicOn (Λ i j) univ :=
    fun i j hij => (hΛ i j hij).1
  have hW : W ≤ continuousRationalInvariantFunctions σ := by
    have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm
      (hmero 0 (Submodule.zero_mem _) 1).2.1
    have hrat := kpExceptionalResidueRationalInvariance D₀ c hOpen hπ hA σ hσ ω l Eis U Λ
      (fun ν hν f hf => hEis ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f))
      hmero hfilter θ hθ
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hcont ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmero θ hθ f hf, hrat f hf⟩
  obtain ⟨L, hL⟩ := hrank ω l hω hl hexc χ hχ Λ hΛ Eis U
    (fun z hz f hf => hEis z hz f hf.1) (fun f hf => hmero f hf.1) θ
    (fun f hf => hθ f hf.1) hb S hS R ψ hψc hψK hψnt
  refine ⟨L, ?_⟩
  intro T hT hact e he
  obtain ⟨u, hu, huN, hur⟩ := exists_continuous_compatibleBorelLift D₀ hOpen hπ hA σ hσ
  refine with_residue_averages D₀ c hOpen hπ hA σ hσ (Nat.succ_pos r) hω hl Eis U
    hEis hmero Λ hΛm θ hθ ?_
  intro B hB _ _ _ m _ _ _ hav
  have hTc : ∀ y, T y ∈ continuousRationalInvariantFunctions σ := fun y => hW (hT y)
  refine borelWhittakerCoefficient_proportional_of_finiteWeights 𝒰 u hu huN hur ψ hψc hψK B m
    L T hTc e ?_
  intro a ha
  let T' := compactAverageMap B m T (fun y => (hTc y).1) a
  have hT' (y) : T' y ∈ W₀ := hav a ha _ (hT y)
  refine ⟨fun y => hW (hle (hT' y)), ?_⟩
  have hact' (v : S) (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
      (y : KPRealizationTensorSpace R) : T' (kpRealizationTensorRep R v g y) =
        Whittaker.rightTranslation ℂ (D₀).cocycle.Extension
          (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs g) (T' y) := by
    funext z
    let j := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
    have hcomm (b : B) : Commute (j g) (b : (D₀).cocycle.Extension) := by
      obtain ⟨x, _, hx⟩ := hB b.property
      have hb' := mem_localCommutant_of_eq_ofInfinite D₀ v (w := b.val) (x := x) hx.symm
      exact ((D₀).mem_localCommutant.mp hb') _
    change (∫ b : B, a b * T (kpRealizationTensorRep R v g y) (z * b) ∂m) =
      ∫ b : B, a b * T y (z * j g * b) ∂m
    rw [hact]
    change (∫ b : B, a b * T y (z * b * j g) ∂m) = _
    simp_rw [mul_assoc, fun b : B => (hcomm b).eq]
  have h := hL T' (by with_reducible_and_instances exact hT')
    (by with_reducible_and_instances exact hact')
  exact h e he

end Cover

/-- Transfer rank one from compact-finite inducing sections to all smooth sections. -/
theorem kpThetaSemilocalWhittakerRankOne_of_kFinite
    (hcont : KPThetaResidueContinuityStatement.{u})
    (hrank : KPThetaSemilocalWhittakerRankOneKFiniteStatement.{u}) :
    KPThetaSemilocalWhittakerRankOneStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaSemilocalWhittakerRankOneProperties_of_kFinite hζ c hc ρ hJ s hs
    hOpen hπ _ _ ε hε
    (hcont K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hrank K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

/-- The two compact-finite inputs and continuity of smooth residues imply factorization. -/
def KPThetaSemilocalWhittakerOfKFinite : Prop :=
  KPThetaFiniteComponentKFiniteStatement.{u} → KPThetaResidueContinuityStatement.{u} →
    KPThetaSemilocalWhittakerRankOneKFiniteStatement.{u} →
    KPThetaSemilocalWhittakerFactorizationStatement.{u}

theorem kpThetaSemilocalWhittakerOfKFinite : KPThetaSemilocalWhittakerOfKFinite.{u} := by
  intro hfin hcont hrank
  exact kpThetaSemilocalWhittakerFromComponents (kpThetaFiniteComponent_of_kFinite hfin)
    (kpThetaSemilocalWhittakerRankOne_of_kFinite hcont hrank)

end Langlands.KazhdanPatterson
