import Langlands.Covering.KazhdanPatterson.KPSelectedIntertwiningFiniteGrid
import Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor

/-! # Product integration of a selected finite grid -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function _root_.MeasureTheory
open IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.LocalFactor.Archimedean
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace

universe u v

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => D.cocycle.Extension
local notation "E" q:max => (D.localCocycle q).Extension
local notation "W" => Equiv.Perm (Fin r)
local notation "I(" w ")" => (permutationInversions r w⁻¹)
local notation "R" => Subtype (NumberField.InfinitePlace.IsReal (K := K))
local notation "C" => Subtype (NumberField.InfinitePlace.IsComplex (K := K))
local notation "P(" S ")" => kpSelectedCoverPlaces S
local notation "T(" S ")" => (Finset.map (Function.Embedding.inl : FinitePlace K ↪ V) S)
local notation "Z(" S ")" => (∀ q : S, E (Sum.inl q.val))
local notation "X(" w ")" => ((R → I(w) → ℝ) × (C → I(w) → ℂ))
local notation "F" q:max => (HeightOneSpectrum.adicAbv K q).Completion

set_option quotPrecheck true

variable (S : Finset (FinitePlace K))

local instance (q : FinitePlace K) : MeasurableSpace (F q) := borel _
local instance (q : FinitePlace K) : BorelSpace (F q) := ⟨rfl⟩

omit [NeZero n] in
/-- Interpolation indexed by the finite subset of selected places can be written
using the original finite-place indices, with the same slice span at each place. -/
theorem kpSelectedFiniteGridReindex
    (φ : (∀ q : P(S), E q.val) → ℂ)
    (hTP : T(S) ⊆ P(S))
    (s : Finset (∀ q : T(S), E q.val))
    (e : ∀ q : T(S), E q.val → E q.val → ℂ)
    (hSpan : ∀ q x, e q x ∈ kpSelectedPlaceSliceSpan φ ⟨q.val, hTP q.property⟩)
    (hInterp : ∀ y, φ y = ∑ z ∈ s,
      φ (fun q => if h : q.val ∈ T(S) then z ⟨q.val, h⟩ else y q) *
        ∏ q : T(S), e q (z q) (y ⟨q.val, hTP q.property⟩)) :
    ∃ (s' : Finset Z(S)) (e' : ∀ q : S, E (Sum.inl q.val) → E (Sum.inl q.val) → ℂ),
      (∀ q x, e' q x ∈ kpSelectedPlaceSliceSpan φ (kpSelectedFiniteIndex S q)) ∧
      ∀ y, φ y = ∑ z ∈ s', φ (kpSelectedFiniteGridUpdate D S z y) *
        ∏ q : S, e' q (z q) (y (kpSelectedFiniteIndex S q)) := by
  let i : S ≃ T(S) := Finset.equivMap _ S
  let b : (∀ q : T(S), E q.val) ↪ Z(S) :=
    ⟨fun z q => z (i q), (Equiv.piCongrLeft (fun q : T(S) => E q.val) i).symm.injective⟩
  refine ⟨s.map b, fun q => e (i q), fun q x => hSpan (i q) x, fun y => ?_⟩
  rw [hInterp y, Finset.sum_map]
  refine Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ ?_
  · congr 1
    funext q
    rcases q with ⟨q | q, hq⟩
    · have hqS := Finset.inl_mem_disjSum.mp hq
      have hqT : (Sum.inl q : V) ∈ T(S) := Finset.mem_map_of_mem _ hqS
      rw [dite_eq_left hqT]
      rfl
    · have hqT : (Sum.inr q : V) ∉ T(S) := by
        rintro h
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
        exact Sum.inl_ne_inr ha
      rw [dite_eq_right hqT]
      rfl
  · exact (Fintype.prod_equiv i _ _ fun _ => rfl).symm

/-- The product Haar measure on the real and complex inversion coordinates. -/
abbrev kpSelectedArchimedeanGridMeasure (w : W) : Measure X(w) :=
  (Measure.pi fun _ : R => Measure.pi fun _ : I(w) => (volume : Measure ℝ)).prod
    (Measure.pi fun _ : C => Measure.pi fun _ : I(w) => complexStandardMeasure.measure)

instance (w : W) : SigmaFinite (kpSelectedArchimedeanGridMeasure (K := K) w) := by
  let : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  let μR : R → Measure (I(w) → ℝ) := fun _ => Measure.pi fun _ : I(w) => volume
  let μC : C → Measure (I(w) → ℂ) :=
    fun _ => Measure.pi fun _ : I(w) => complexStandardMeasure.measure
  let (q : R) : SigmaFinite (μR q) := Measure.pi.sigmaFinite _
  let (q : C) : SigmaFinite (μC q) := Measure.pi.sigmaFinite _
  exact inferInstanceAs (SigmaFinite ((Measure.pi μR).prod (Measure.pi μC)))

private def kpSelectedFiniteCoordinateEquiv (q : FinitePlace K) :
    FiniteCompletion K q ≃ᵐ F q :=
  (finitePlaceCompletionContinuousMulEquiv q).symm.toHomeomorph.toMeasurableEquiv

/-- Transport a selected finite Haar measure to the completion used by the cover. -/
def kpSelectedFiniteLocalMeasure (q : FinitePlace K) (μ : Measure (FiniteCompletion K q)) :
    Measure (F q) :=
  μ.map (kpSelectedFiniteCoordinateEquiv q)

theorem kpSelectedFiniteLocalMeasure_isAddHaarMeasure (q : FinitePlace K)
    (μ : Measure (FiniteCompletion K q)) [μ.IsAddHaarMeasure] :
    (kpSelectedFiniteLocalMeasure q μ).IsAddHaarMeasure :=
  (finitePlaceCompletionRingEquiv q).symm.toAddEquiv.isAddHaarMeasure_map μ
    (finitePlaceCompletionContinuousMulEquiv q).symm.continuous
    (finitePlaceCompletionContinuousMulEquiv q).continuous

set_option maxHeartbeats 850000 in
/-- The pointwise grid expansion integrates term by term when each archimedean
kernel and each finite-place kernel is integrable. Each finite-place integral
uses the local completion and transported Haar measure. -/
def KPSelectedGridIntegralStatement : Prop :=
  ∀ (f : G → ℂ) (ν : Fin r → ℂ) (w : W) (a x : D.RestrictedLocalCovers)
    (s : Finset Z(S)) (e : ∀ q : S, E (Sum.inl q.val) → E (Sum.inl q.val) → ℂ)
    (μ : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, SigmaFinite (μ q)],
    let μArch := kpSelectedArchimedeanGridMeasure (K := K) w
    let μS := Measure.pi fun q : S => Measure.pi fun _ : I(w) => μ q
    let μF := fun q : S => Measure.pi fun _ : I(w) => kpSelectedFiniteLocalMeasure q.val (μ q)
    let g := fun t => kpSelectedArchimedeanGridKernel D hA S f ν w a x t
    let k (t : Z(S)) (q : S) : (I(w) → F q.val) → ℂ :=
      kpIntertwiningLocalFactor D hA ν w a x (.inl q.val) (e q (t q))
    (∀ b, kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b =
      ∑ t ∈ s, g t b.1 * ∏ q : S, k t q
        (fun i => (finitePlaceCompletionRingEquiv q.val).symm (b.2 q i))) →
    (∀ t ∈ s, Integrable (g t) μArch) →
    (∀ t ∈ s, ∀ q : S, Integrable (k t q) (μF q)) →
    (∫ b, kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b ∂(μArch.prod μS)) =
      ∑ t ∈ s, (∫ b, g t b ∂μArch) * ∏ q : S, ∫ b, k t q b ∂(μF q)

set_option maxHeartbeats 850000 in
theorem kpSelectedGridIntegral : KPSelectedGridIntegralStatement D hA S := by
  intro f ν w a x s e μ hSigma μArch μS μF g k hGrid hArch hFin
  let : SigmaFinite μArch :=
    inferInstanceAs (SigmaFinite (kpSelectedArchimedeanGridMeasure (K := K) w))
  let η (q : S) : (I(w) → FiniteCompletion K q.val) ≃ᵐ (I(w) → F q.val) :=
    MeasurableEquiv.piCongrRight fun _ => kpSelectedFiniteCoordinateEquiv q.val
  have hη (q : S) :
      MeasurePreserving (η q) (Measure.pi fun _ : I(w) => μ q) (μF q) := by
    exact measurePreserving_pi (fun _ : I(w) => μ q)
      (fun _ : I(w) => kpSelectedFiniteLocalMeasure q.val (μ q))
      (hν := fun _ => (kpSelectedFiniteCoordinateEquiv q.val).sigmaFinite_map) fun _ =>
        ⟨(kpSelectedFiniteCoordinateEquiv q.val).measurable, rfl⟩
  let kf := fun t (b : ∀ q : S, I(w) → FiniteCompletion K q.val) =>
    ∏ q : S, k t q (η q (b q))
  let m := fun t (b : X(w) × (∀ q : S, I(w) → FiniteCompletion K q.val)) =>
    g t b.1 * kf t b.2
  have hm (t : Z(S)) (ht : t ∈ s) : Integrable (m t) (μArch.prod μS) := by
    have hk : Integrable (kf t) μS := Integrable.fintype_prod_dep fun q =>
      ((hη q).integrable_comp_emb (η q).measurableEmbedding).mpr (hFin t ht q)
    exact (hArch t ht).mul_prod hk
  have hExpand : kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x =
      fun b => ∑ t ∈ s, m t b := funext hGrid
  rw [hExpand, integral_finsetSum s hm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∫ b, g t b.1 * kf t b.2 ∂(μArch.prod μS)) = _
  rw [integral_prod_mul (g t) (kf t)]
  unfold kf μS
  rw [integral_fintype_prod_eq_prod (fun q b => k t q (η q b))]
  congr 1
  exact Finset.prod_congr rfl fun q _ => (hη q).integral_comp' (k t q)

end Langlands.KazhdanPatterson
