import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments
import Langlands.Covering.KazhdanPatterson.KPProjectedFlatFamily
import Langlands.Covering.KazhdanPatterson.KPFiniteFamilyComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinProjectedContinuation
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSeriesLinearity
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy
import Langlands.Covering.CentralCoverTorusFunctionalEquation

/-! # Equivariance of normalized limits on compact-finite inducing sections -/

noncomputable section

open Filter MeasureTheory Set Topology
open Langlands.Analysis.CompactHeightAverage Langlands.CompactRepresentativeWeights
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.GroupScheme.GeneralLinear NumberField
open scoped Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u w

set_option maxHeartbeats 1400000 in
/-- Equivariance on the inducing space of a finite cover with the given local
projections and rational splitting. -/
theorem kpEisensteinLimitEquivarianceKFiniteProperties
  {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) :
  KPEisensteinLimitEquivarianceKFiniteProperties D c hOpen hπ hA σ hσ ε := by
  classical
  intro ω l hω hl S Eis U hEis hm ν₀ _ a ha N hN f hf f' hf' h F F' hF hF' he
  let E := D.cocycle.Extension
  let P := kpNumberFieldAdelicProjection D
  let T := kpEisensteinSections D c σ hOpen hπ hA hσ ω
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have : T2Space E := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let B := standardCompactPreimage P
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    ((kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
      (isCompact_standardCompact K r))
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  let μ : Measure B := Measure.haarMeasure ⊤
  have he' : ∀ x, flatBorelFamily P f' ν₀ x = flatBorelFamily P f ν₀ (x * h) := by
    rw [hF.eq_flatBorelFamily, hF'.eq_flatBorelFamily] at he
    exact congrFun he
  have hB : infiniteSubgroupPreimage (kpCoverProjection D) (kpArchimedeanCompact K r) =
      infiniteCompactPreimage P := by
    unfold kpArchimedeanCompact
    rw [infiniteSubgroupPreimage_generalLinear, generalLinearMatrixProjection_kpCoverProjection]
    rfl
  have hfin := hf'.2
  unfold IsInfiniteSubgroupFinite at hfin
  rw [hB] at hfin
  obtain ⟨hcont, -, hlevel, -, -⟩ :=
    (mem_borelInducedFunctions P (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      _ _ ω f').mp (Submodule.mem_inf.mp hf'.1).1
  have hfull := finite_standardCompactPreimage P
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hlevel hfin
  have hproj (w : C(B, ℂ)) (b) (hb : b ∈ S) :=
    kpEisensteinProjectedContinuation μ w D c hOpen hπ hA σ hσ hω hl hb.1 hb.2
      (Φ := fun z => Eis z b) (fun z hz => hEis z hz b hb) (hm b hb) ha (hN b hb)
  funext g
  let q (k : B) : E := g * k * h
  let q' (k : B) : E := g * k
  have hq' : Continuous q' := continuous_const.mul continuous_subtype_val
  have hq : Continuous q := hq'.mul continuous_const
  let L : C(B, ℂ) := ⟨fun k => N f (q k), (hproj 0 f hf).1.comp hq⟩
  let R : C(B, ℂ) := ⟨fun k => N f' (q' k), (hproj 0 f' hf').1.comp hq'⟩
  suffices hh : L = R by
    change N f' g = N f (g * h)
    simpa only [L, R, ContinuousMap.coe_mk, q, q', Subgroup.coe_one, mul_one] using
      (DFunLike.congr_fun hh (1 : B)).symm
  apply eq_of_finiteWeights μ
  intro w hw
  obtain ⟨hmer, ht, hsum⟩ := (hproj w f hf).2 q hq
  obtain ⟨hmer', ht', hsum'⟩ := (hproj w f' hf').2 q' hq'
  obtain ⟨v, hdim, hv, hvfin, hvd, hflat, hflat'⟩ := exists_projectedFlatFamily μ w hw
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
    (kpNumberFieldAdelicProjection_surjective D) hcont hfull he' T (by
      intro χ hχ
      exact rightAverage_mem_kpEisensteinSections D c hOpen hπ hA σ hσ
        (iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ
          hf'.1 hχ (P h)) μ (i := B.subtype) continuous_subtype_val w)
  let W := Submodule.span ℂ (Set.range v)
  have hWT : W ≤ T := Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact hv z)
  have hWS (b : W) : (b : E → ℂ) ∈ S := by
    refine ⟨hWT b.2, isInfiniteSubgroupFinite_of_mem_span _ _ ?_ b.2⟩
    rintro _ ⟨z, rfl⟩
    unfold IsInfiniteSubgroupFinite
    rw [hB]
    have := hvfin z
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (Set.range fun k : B => fun x : E => v z (x * k)))
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span (s := Set.range fun k : B => fun x : E => v z (x * k))
      ⟨⟨k, infiniteCompactPreimage_le_standardCompactPreimage P k.2⟩, rfl⟩
  let u (z) : W := ⟨v z, Submodule.subset_span (mem_range_self z)⟩
  let Λ (z) (hz : z ∈ kpEisensteinConvergenceSet l) : W →ₗ[ℂ] ℂ :=
    (LinearMap.proj g).comp ((kpFlatEisensteinSeriesLinear D c σ hOpen hπ hA hσ hω hl z hz).comp
      (Submodule.inclusion hWT))
  have hne : (kpEisensteinConvergenceSet l).Nonempty := by
    obtain ⟨a, ha⟩ := exists_isKPEisensteinDominant_add_re l
    obtain ⟨z, hz⟩ := nonempty_setOf_isKPRegularParameter r a
    exact ⟨z, ha z hz⟩
  refine eq_normalizedLimits_of_finiteFamily u hvd (isOpen_kpEisensteinConvergenceSet l) hne Λ
    ?_ hmer hmer' ?_ ?_ ht ht'
  · intro b
    have hb := hWS b
    refine ⟨fun z => Eis z b g, N b g, hm b hb g, ?_, ?_⟩
    · intro z hz
      exact congrFun (hEis z hz b hb _ (isFlatBorelFamily_flatBorelFamily P b)) g
    · obtain ⟨H, hH, h0, hEq⟩ := hN b hb g
      rw [← h0]
      have heq : (fun z => a z * Eis z b g) =ᶠ[𝓝[U] ν₀] H := eventually_nhdsWithin_iff.mpr hEq
      exact hH.continuousAt.continuousWithinAt.tendsto.congr' heq.symm
  · intro z hz
    rw [hsum z hz]
    change _ = genuineEisensteinSeries σ (BlockShape.singletons r) (flatBorelFamily P (v z) z) g
    unfold genuineEisensteinSeries
    apply tsum_congr
    intro γ
    rw [hflat]
    simp only [q, mul_assoc]
    rfl
  · intro z hz
    rw [hsum' z hz]
    change _ = genuineEisensteinSeries σ (BlockShape.singletons r) (flatBorelFamily P (v ν₀) z) g
    unfold genuineEisensteinSeries
    apply tsum_congr
    intro γ
    rw [hflat']
    simp only [q', mul_assoc]
    rfl

/-- Equivariance of normalized limits for compact-finite Kazhdan–Patterson sections. -/
theorem kpEisensteinLimitEquivarianceKFinite : KPEisensteinLimitEquivarianceKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε _
  exact kpEisensteinLimitEquivarianceKFiniteProperties _ c hOpen hπ _ _ _ ε

end Langlands.KazhdanPatterson
