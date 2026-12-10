import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedTensorIntegral
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts

/-! # The finite selected kernel in local root coordinates -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open IsDedekindDomain KTheory ValuativeRel _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u v

variable {K : Type u} [Field K] [NumberField K]

local notation "Fᵥ" v:arg => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)

private local instance (v : FinitePlace K) : MeasurableSpace (Fᵥ v) := borel _
private local instance (v : FinitePlace K) : MeasurableSpace (FiniteCompletion K v) := borel _
private local instance (v : FinitePlace K) : BorelSpace (Fᵥ v) := ⟨rfl⟩
private local instance (v : FinitePlace K) : BorelSpace (FiniteCompletion K v) := ⟨rfl⟩

/-- The finite Haar measure in the Hilbert completion coordinates. -/
def kpFiniteSelectedHaar (v : FinitePlace K) (μ : Measure (FiniteCompletion K v)) :
    Measure (Fᵥ v) :=
  μ.map (finitePlaceCompletionRingEquiv v).symm

private def kpFiniteSelectedHaarEquiv (v : FinitePlace K) : FiniteCompletion K v ≃ᵐ Fᵥ v :=
  (finitePlaceCompletionContinuousMulEquiv v).symm.toHomeomorph.toMeasurableEquiv

private theorem measurePreserving_kpFiniteSelectedHaarEquiv (v : FinitePlace K)
    (μ : Measure (FiniteCompletion K v)) :
    MeasurePreserving (kpFiniteSelectedHaarEquiv v) μ (kpFiniteSelectedHaar v μ) :=
  ⟨(kpFiniteSelectedHaarEquiv v).measurable, rfl⟩

theorem kpFiniteSelectedHaar_isAddHaarMeasure (v : FinitePlace K)
    (μ : Measure (FiniteCompletion K v)) [μ.IsAddHaarMeasure] :
    (kpFiniteSelectedHaar v μ).IsAddHaarMeasure :=
  (finitePlaceCompletionRingEquiv v).symm.toAddEquiv.isAddHaarMeasure_map μ
    (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
    (finitePlaceCompletionContinuousMulEquiv v).continuous

/-- Transport preserves the mass of the ring of integers. -/
theorem kpFiniteSelectedHaar_ringOfIntegers (v : FinitePlace K)
    (μ : Measure (FiniteCompletion K v)) :
    kpFiniteSelectedHaar v μ (FML.ringOfIntegers (Fᵥ v) : Set (Fᵥ v)) =
      μ (v.adicCompletionIntegers K) := by
  rw [← (measurePreserving_kpFiniteSelectedHaarEquiv v μ).map_eq,
    (kpFiniteSelectedHaarEquiv v).measurableEmbedding.map_apply]
  congr 1
  ext t
  change (finitePlaceCompletionRingEquiv v).symm t ∈ FML.ringOfIntegers (Fᵥ v) ↔
    t ∈ v.adicCompletionIntegers K
  exact (by
    simpa only [RingEquiv.apply_symm_apply] using
      (finitePlaceCompletionRingEquiv_mem_integers_iff v
        ((finitePlaceCompletionRingEquiv v).symm t)).symm)

/-- A selected finite place regarded as an index for the local covering groups. -/
def kpSelectedFiniteCoverPlace {S : Finset (FinitePlace K)} (v : S) :
    kpSelectedCoverPlaces S :=
  ⟨.inl v.val, Finset.inl_mem_disjSum.mpr v.property⟩

section Comparison

variable {n : ℕ} [NeZero n] {m : ℕ} {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) {S : Finset (FinitePlace K)} (v : S)

set_option hygiene false in
local notation "q" => (Sum.inl v.val : NumberFieldPlace K)
set_option hygiene false in
local notation "F" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v.val)
local notation "L" => D.RestrictedLocalCovers
set_option quotPrecheck false in
local notation "E₀" => (D.localCocycle q).Extension

variable (C : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0)
  (e : (D.localCocycle (Sum.inl v.val)).Extension ≃* C.Extension)

include hn in
/-- The selected finite kernel agrees with the upper power lift in the local coordinates. -/
theorem kpFiniteSelectedLocalKernel_eq
    (he : ∀ y, projection C (e y) = projection (D.localCocycle q) y)
    (ν : Fin (m + 1) → ℂ) (i : Fin m) (a x : L) (Φ : E₀ → ℂ) (Ψ : C.Extension → ℂ)
    (hΨ : ∀ y, kpLocalHeightCharacter D ν q y * Φ y = Ψ (e y))
    (t : FiniteCompletion K v.val) :
    kpAdjacentSelectedLocalKernel D hA S ν (simpleSwap i) a x (kpSelectedFiniteCoverPlace v) Φ t =
      Ψ (e (a q) * kpTransvectionPowerLift C (simpleSwap_castSucc_ne_succ i)
        ((finitePlaceCompletionRingEquiv v.val).symm t) * e (x q)) := by
  change kpIntertwiningLocalFactor D hA ν (simpleSwap i) a x q Φ
      (fun _ => (finitePlaceCompletionRingEquiv v.val).symm t) = _
  rw [kpFinitePlaceIntertwiningLocalFactor_eq D hA v.val C hn e he ν (simpleSwap i) a x Φ Ψ hΨ,
    kpInversionLift_simpleSwap]

/-- Integrability and the value of the selected finite integral are preserved when the
finite additive Haar measure and the kernel are transported to the Hilbert completion. -/
def KPFiniteSelectedLocalIntegralStatement : Prop :=
  (∀ y, projection C (e y) = projection (D.localCocycle q) y) →
  ∀ (ν : Fin (m + 1) → ℂ) (i : Fin m) (a x : L) (Φ : E₀ → ℂ) (Ψ : C.Extension → ℂ),
    (∀ y, kpLocalHeightCharacter D ν q y * Φ y = Ψ (e y)) →
    ∀ (μ : Measure (FiniteCompletion K v.val)),
      let f := kpAdjacentSelectedLocalKernel D hA S ν (simpleSwap i) a x
        (kpSelectedFiniteCoverPlace v) Φ
      let f' := fun t : F =>
        Ψ (e (a q) * kpTransvectionPowerLift C (simpleSwap_castSucc_ne_succ i) t * e (x q))
      (Continuous f' → Measurable f) ∧
        (Integrable f μ ↔ Integrable f' (kpFiniteSelectedHaar v.val μ)) ∧
        ((∫ t, f t ∂μ) = ∫ t, f' t ∂(kpFiniteSelectedHaar v.val μ))

include hn in
theorem kpFiniteSelectedLocalIntegral : KPFiniteSelectedLocalIntegralStatement D hA v C e := by
  intro he ν i a x Φ Ψ hΨ μ f f'
  let η := kpFiniteSelectedHaarEquiv v.val
  have hm := measurePreserving_kpFiniteSelectedHaarEquiv v.val μ
  have hf : f = f' ∘ η := funext
    (kpFiniteSelectedLocalKernel_eq D hA v C hn e he ν i a x Φ Ψ hΨ)
  rw [hf]
  exact ⟨fun h => h.measurable.comp η.measurable, hm.integrable_comp_emb η.measurableEmbedding,
    hm.integral_comp' f'⟩

end Comparison

end Langlands.KazhdanPatterson
