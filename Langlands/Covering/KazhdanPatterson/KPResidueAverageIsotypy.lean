import Langlands.Covering.KazhdanPatterson.KPCompactAverageIsotypy
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueCompactAverage
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite
import Langlands.Covering.KazhdanPatterson.KPBlockSiegelHeightMoments

/-! # Isotypy of smooth residues from compact-finite residues -/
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
open Langlands.FiniteVectors
private theorem weight_finite_span {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (a : C(B, ℂ)) (ha : a ∈ finiteWeights) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun b : B => fun t => a (b⁻¹ * t))) := by
  let S := orbitSpan leftRegular a
  let : FiniteDimensional ℂ S := (mem_finiteWeights a).mp ha
  let j : C(B, ℂ) →ₗ[ℂ] B → ℂ := ContinuousMap.coeFnLinearMap ℂ
  apply Submodule.finiteDimensional_of_le (S₂ := S.map j)
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact ⟨leftRegular b a, action_mem_orbitSpan _ _ _, rfl⟩

private theorem residue_span_eq_range {X : Type*} (S : Submodule ℂ (X → ℂ))
    (θ : (X → ℂ) → X → ℂ) (ha : ∀ f ∈ S, ∀ g ∈ S, θ (f + g) = θ f + θ g)
    (hs : ∀ c : ℂ, ∀ f ∈ S, θ (c • f) = c • θ f) :
    ∀ x ∈ Submodule.span ℂ (θ '' (S : Set _)), ∃ f ∈ S, θ f = x := by
  let q : S →ₗ[ℂ] X → ℂ :=
    { toFun := fun f => θ f
      map_add' := fun f g => ha f f.property g g.property
      map_smul' := fun a f => hs a f f.property }
  have h : Submodule.span ℂ (θ '' (S : Set _)) ≤ LinearMap.range q := by
    apply Submodule.span_le.mpr
    rintro x ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  intro x hx
  obtain ⟨f, rfl⟩ := h hx
  exact ⟨f, f.property, rfl⟩

universe u w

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
/-- Isotypy on compact-finite sections implies the same conclusion for all smooth
sections when the acting group commutes with the compact group at infinity. -/
theorem residue_isotypic_of_archimedeanFinite [Finite A] (hr : 0 < r)
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hadm : IsAdmissible ρ) (j : G →* E) (hj : Continuous j)
    (hinf : ∀ g, AdelicGL.infinite K r (p (j g)) = 1)
    (hcomm : ∀ g (b : infiniteCompactPreimage p), Commute (j g) (b : E))
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (Eis : (Fin r → ℂ) → (E → ℂ) → E → ℂ) (U : Set (Fin r → ℂ))
    (hdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ 𝒮, ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily p f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ 𝒮, ∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ)
    (θ : (E → ℂ) → E → ℂ) (hθ : IsKPExceptionalResidue D 𝒮 Λ Eis U θ)
    (hiso : IsRightTranslationIsotypic ρ j (Submodule.span ℂ (θ '' (𝒮₀ : Set _)))) :
    IsRightTranslationIsotypic ρ j (Submodule.span ℂ (θ '' (𝒮 : Set _))) := by
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  have hlin := hθ.map_add_smul D c hOpen hπ hA σ hσ ω hω hl hdom hmer hΛ
  have hw := residue_span_eq_range 𝒮 θ hlin.1 hlin.2
  have hw₀ := residue_span_eq_range 𝒮₀ θ (fun f hf g hg => hlin.1 f hf.1 g hg.1)
    (fun a f hf => hlin.2 a f hf.1)
  have hcov (f) (hf : f ∈ 𝒮) (g : G) :
      θ (Whittaker.rightTranslation ℂ E (j g) f) = Whittaker.rightTranslation ℂ E (j g) (θ f) := by
    have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛ (hmer 0 (Submodule.zero_mem _) 1).2.1
    exact kpExceptionalResidue_rightTranslation_of_infinite_eq_one D c hOpen hπ hA σ hσ ω
      hω hl hdom hmer hfilter hθ hf (hinf g)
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
  refine isRightTranslationIsotypic_of_compactAverage ρ hadm j _ _ ?_ ?_ ?_ ?_ B m ?_ ?_ ?_ hiso
  · exact Submodule.span_mono (Set.image_mono fun _ hf => hf.1)
  · intro g x hx
    obtain ⟨f, hf, rfl⟩ := hw x hx
    exact Submodule.subset_span ⟨_, rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf
      (j g), hcov f hf g⟩
  · intro g x hx
    obtain ⟨f, hf, rfl⟩ := hw₀ x hx
    exact Submodule.subset_span ⟨_, rightTranslation_mem_kpArchimedeanFiniteEisensteinSections
      D c hOpen hπ hA σ hσ ω hf (hinf g), hcov f hf.1 g⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := hw x hx
    have hlevel := ((mem_borelInducedFunctions _ _ _ _ _ _).mp (Submodule.mem_inf.mp hf).1).2.2.1
    have hN : ∀ᶠ g in 𝓝 (1 : G), ∀ e, f (e * j g) = f e := by
      have ht : Tendsto j (𝓝 1) (𝓝 1) := by simpa only [map_one] using hj.tendsto 1
      filter_upwards [ht.eventually hlevel] with g hg
      exact hg (hinf g)
    filter_upwards [hN] with g hg
    rw [← hcov f hf g]
    exact congrArg θ (funext hg)
  · intro g b
    exact hcomm g ⟨b, by rw [← hB_eq]; exact b.property⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := hw x hx
    exact (hav f hf 0).2.1
  · intro a ha x hx
    obtain ⟨f, hf, rfl⟩ := hw x hx
    refine Submodule.subset_span ⟨_, ?_, (hav f hf a).2.2⟩
    apply (mem_kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ).mpr
    exact ⟨(hav f hf a).1, InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage
      Kinf m a (⟨f, hf.1.1⟩ : C(E, ℂ)) (weight_finite_span a ha)⟩

end Langlands.KazhdanPatterson
