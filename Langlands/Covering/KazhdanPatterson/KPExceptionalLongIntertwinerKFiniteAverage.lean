import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompactFiniteCocycle
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingKFiniteStatement

/-! # Detection of a normalized intertwining operator by compact-finite sections -/

noncomputable section

open AlgebraicGeometry Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical commutatorElement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme.GeneralLinear Langlands.CompactRepresentativeWeights
open Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "conjugate" => kpEisensteinWeylCharacter D c σ hσ

private local instance : TopologicalSpace E := D.adelicTopology

private abbrev sourceStrip (n : ℕ) (l : Fin r → ℝ) : Set V :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hroot : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPEisensteinCharacter D c σ ε ω →
    ∀ i j : Fin r, i ≠ j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D c ω i j χ)
  (hcomm : ∀ i j : Fin r, i ≠ j → ∀ (x y : D.cocycle.Extension) (t u : Ideles K),
    kpNumberFieldAdelicProjection D x = kpCorootMatrix i j t →
    kpNumberFieldAdelicProjection D y = kpCorootMatrix i j u →
    ⁅x, y⁆ ^ (n * (n - 1) / 2) = 1)

set_option maxHeartbeats 1600000 in
include hN hμ hroot hcomm in
/-- A nonzero normalized flat value in the strip is detected on some archimedean
compact-finite section. -/
theorem IsKPNormalizedIntertwiningFamily.exists_compactFinite_ne_zero
    {ω : Ω} {l : Fin r → ℝ} (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hl : IsKPEisensteinExponent D c ω l) (w : W) {ν : V} (hν : ν ∈ sourceStrip n l)
    {f : E → ℂ} (hf : f ∈ S ω) (hne : N w (flatBorelFamily P f ν) ≠ 0) :
    ∃ u ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω,
      N w (flatBorelFamily P u ν) ≠ 0 := by
  have := D.adelic_isTopologicalGroup hOpen
  by_contra! hzero
  apply hne
  obtain ⟨χ, Λ, hχ, hχinv, hΛ⟩ := exists_kpIntertwiningNormalizationFactors hA (hroot ω hω) hcomm
  have hsec (w : W) {f' : E → ℂ} (hf' : f' ∈ S ω) (z : V) (hz : z ∈ sourceStrip n l) :
      kpNormalizedFlatSection D N w (flatBorelFamily P f') z ∈ S (conjugate w ω) := by
    have hw := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω
      (conjugate w ω)).mpr rfl
    exact hN.kpNormalizedFlatSection_mem_sections hμ hω hl hχ hχinv hΛ hroot hcomm w hw hf'
      (isFlatBorelFamily_flatBorelFamily P f') hz
  have hP := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hc {ω' : Ω} {w : W} {F : V → E → ℂ} {z : V}
      (h : kpNormalizedFlatSection D N w F z ∈ S ω') : Continuous (N w (F z)) := by
    rw [← flatBorelFamily_kpNormalizedFlatSection (D := D) (N := N) w F z]
    exact continuous_flatBorelFamily_apply hP h.1.1 _
  have hleft := hc (hsec w hf ν hν)
  let G := kpLinearScheme K r
  have hsmooth := smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : Smooth (G).X.hom := hsmooth.smooth
  have hcalc := adelicDifferentialCommutator_of_smooth K G hsmooth
  have : T2Space E := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).t2Space
  let Kinf := kpArchimedeanCompact K r
  let B := infiniteSubgroupPreimage (kpCoverProjection D) Kinf
  have hB_eq : B = infiniteCompactPreimage P := by
    change infiniteSubgroupPreimage (kpCoverProjection D) (kpArchimedeanCompact K r) = _
    unfold kpArchimedeanCompact
    rw [infiniteSubgroupPreimage_generalLinear, generalLinearMatrixProjection_kpCoverProjection]
    rfl
  have hBc : IsCompact (B : Set E) := by
    rw [hB_eq]
    exact (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ).isCompact_preimage
      ((isCompact_standardInfiniteCompact K r).image (AdelicGL.ofInfinite K r).continuous)
  have hB (k : B) : P k ∈ standardCompact K r := by
    have hk : (k : E) ∈ infiniteCompactPreimage P := hB_eq ▸ k.property
    obtain ⟨k', hk', hkk'⟩ := hk
    rw [← hkk']
    change (AdelicGL.ofInfinite K r) k' ∈ standardCompact K r
    apply (mem_standardCompact_iff K r _).mpr
    exact ⟨by rw [AdelicGL.infinite_ofInfinite]; exact hk',
      by rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair]; exact one_mem _⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  let m : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure m :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  refine eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq B m hleft continuous_zero ?_
  intro τ g
  let α := Langlands.Archimedean.isotypicWeight τ.2.1 τ.2.2
  let avg := coverRightCompactKernelAverage B m α
  have hfa : avg f ∈ S ω :=
    coverRightCompactKernelAverage_mem_kpEisensteinSections B m α hsmooth hcalc hf
  have hfin : IsInfiniteCompactFinite P (avg f) := by
    have ht := InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage Kinf m α
      (⟨f, hf.1.1⟩ : C(E, ℂ)) (finiteDimensional_span_isotypicWeight_translates τ.2.1 τ.2.2)
    have he := (isInfiniteSubgroupFinite_generalLinear_iff (kpCoverProjection D) (avg f)).mp ht
    simpa only [generalLinearMatrixProjection_kpCoverProjection] using he
  have havg := hN.flatValue_coverRightCompactKernelAverage B m α hB hμ hω hl hχ hχinv hΛ
    w hf hfa (hsec w hf) ν hν
  rw [hzero _ ⟨hfa, hfin⟩] at havg
  refine (congrFun havg.symm g).trans ?_
  simp [coverRightCompactKernelAverage]

end Langlands.KazhdanPatterson
