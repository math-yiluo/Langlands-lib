import Langlands.Covering.KazhdanPatterson.KPSelectedLocalNumerators
import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedTensorIntegral
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceProductHaar
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceRegroup

/-! # Product integration of selected-place tensors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open Function _root_.MeasureTheory IsDedekindDomain
open NumberField (mixedEmbedding InfinitePlace)
open Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.KTheory Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open RestrictedProductCocycleData
open scoped Classical RestrictedProduct

open private kpSelectedCoverCoordinate_apply from
  Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedTensorIntegral
open private measurePreserving_transpose from
  Langlands.Covering.KazhdanPatterson.KPSelectedPlaceRegroup
open private padPlaces padPlaces_apply_mem padPlaces_apply_notMem from
  Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact

universe u v w

variable {K : Type u} [Field K] [NumberField K]

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K
set_option hygiene false in
local notation "F" q:max => placeCompletion K q
local notation "P" S:arg => kpSelectedCoverPlaces S

private local instance (q : V) : MeasurableSpace (F q) := borel _
private local instance (q : V) : BorelSpace (F q) := ⟨rfl⟩
private local instance (v : FinitePlace K) :
    MeasurableSpace (NumberField.HeightOneSpectrum.adicAbv K v).Completion := borel _
private local instance (v : FinitePlace K) :
    BorelSpace (NumberField.HeightOneSpectrum.adicAbv K v).Completion := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

variable (μfin : ∀ v, Measure (FiniteCompletion K v)) [∀ v, (μfin v).IsAddHaarMeasure]

private theorem sigmaFinite_kpSelectedCoverHaar (q : V) :
    SigmaFinite (kpSelectedCoverHaar μfin q) := by
  rcases q with v | v
  · let e : FiniteCompletion K v ≃ᵐ F (.inl v) :=
      (finitePlaceCompletionContinuousMulEquiv v).symm.toHomeomorph.toMeasurableEquiv
    exact e.sigmaFinite_map
  · exact sigmaFinite_kpSelectedInfiniteHaar v

private theorem measurePreserving_selectedCoverCoordinates (S : Finset (FinitePlace K)) :
    MeasurePreserving (kpSelectedCoverCoordinates S)
      (kpSelectedPlaceMeasure (fun v : S => μfin v.val))
      (Measure.pi fun q : P S => kpSelectedCoverHaar μfin q.val) := by
  let e := kpSelectedCoverIndexEquiv S
  let X := KPSelectedProductCompletion S
  let μX := kpSelectedProductHaar S (fun v => μfin v.val)
  let j (q : P S) : X (e q) ≃ᵐ F q.val := by
    rcases q with ⟨v | v, hv⟩
    · exact (finitePlaceCompletionContinuousMulEquiv v).symm.toHomeomorph.toMeasurableEquiv
    · exact MeasurableEquiv.refl _
  have hj (q : P S) : MeasurePreserving (j q) (μX (e q)) (kpSelectedCoverHaar μfin q.val) := by
    rcases q with ⟨v | v, hv⟩
    · exact ⟨(j ⟨.inl v, hv⟩).measurable, rfl⟩
    · exact MeasurePreserving.id _
  let : ∀ q : P S, SigmaFinite (kpSelectedCoverHaar μfin q.val) := fun q =>
    sigmaFinite_kpSelectedCoverHaar μfin q.val
  have h₁ := measurePreserving_kpSelectedProductCoordinates S (fun v => μfin v.val)
    (fun _ => inferInstance)
  let π := MeasurableEquiv.piCongrLeft X e
  have h₂ : MeasurePreserving π.symm (Measure.pi μX) (Measure.pi fun q => μX (e q)) :=
    (measurePreserving_piCongrLeft μX e).symm π
  have h₃ := measurePreserving_pi (fun q => μX (e q)) (fun q => kpSelectedCoverHaar μfin q.val) hj
  convert h₃.comp (h₂.comp h₁) using 1
  funext t q
  change kpSelectedCoverCoordinates S t q = j q (π.symm (kpSelectedProductCoordinates S t) q)
  have hq : π.symm (kpSelectedProductCoordinates S t) q = kpSelectedProductCoordinates S t (e q) :=
    (MeasurableEquiv.piCongrLeft_apply_apply e (π.symm (kpSelectedProductCoordinates S t)) q).symm.trans
      (congrFun (π.apply_symm_apply _) (e q))
  rw [hq, ← kpSelectedProductToCover_comp, ← kpSelectedCoverCoordinate_apply]
  rcases q with ⟨v | v, hv⟩ <;> rfl

private theorem map_selectedCoverProductHaar (S : Finset (FinitePlace K))
    (ι : Type v) [Fintype ι] (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (hfin : ∀ v : S, μfin v.val (v.val.adicCompletionIntegers K) = 1) :
    ((Measure.pi fun _ : ι => μ).restrict (integralOutside ι S)).map
      (fun (y : ι → Adeles K) (q : P S) i => kpAdeleEval q.val (y i)) =
    ((ENNReal.ofReal (kpSelectedPlaceCovolume K))⁻¹ ^ Fintype.card ι) •
      Measure.pi (fun q : P S => Measure.pi fun _ : ι => kpSelectedCoverHaar μfin q.val) := by
  let : ∀ q : P S, SigmaFinite (kpSelectedCoverHaar μfin q.val) := fun q =>
    sigmaFinite_kpSelectedCoverHaar μfin q.val
  let g (y : ι → Adeles K) i := kpSelectedPlaceCoordinates S (y i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    (measurable_kpSelectedPlaceCoordinates S).comp (measurable_pi_apply i)
  have hmap := kpMapSelectedPlaceProductHaar ι μ (fun v : S => μfin v.val) hμ hfin
  have h₁ := measurePreserving_selectedCoverCoordinates μfin S
  have h₂ := measurePreserving_pi (ι := ι) _ _ (fun _ => h₁)
  have h₃ := measurePreserving_transpose (ι := ι)
    (fun q : P S => kpSelectedCoverHaar μfin q.val)
  have ht := h₃.comp h₂
  have hcomp : (fun (y : ι → Adeles K) (q : P S) i => kpAdeleEval q.val (y i)) =
      ((fun (x : ι → ∀ q : P S, F q.val) q i => x i q) ∘
        (fun a (i : ι) => kpSelectedCoverCoordinates S (a i))) ∘ g := by
    funext y q i
    exact (congrFun (kpSelectedCoverCoordinates_adele S (y i)) q).symm
  rw [hcomp, ← Measure.map_map ht.measurable hg, hmap, Measure.map_smul, ht.map_eq]
  exact ht.aemeasurable

variable {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "G" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" q:max => (D.localCocycle q).Extension
local notation "I(" w ")" => ↥(permutationInversions r w⁻¹)

set_option maxHeartbeats 1300000 in
private theorem selectedFactor_eq_tensorSum {ι : Type v} (s : Finset ι) (c : ι → ℂ)
    (S : Finset (FinitePlace K)) (f : G → ℂ)
    (e : ι → ∀ q : P S, E q.val → ℂ)
    (Φ : ∀ q, E q → ℂ) (hΦ : ∀ q ∉ P S, Φ q 1 = 1)
    (hf : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      (∑ k ∈ s, c k * ∏ q : P S, e k q (z q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val))
    (ν : Fin r → ℂ) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers) (y : I(w) → Adeles K) :
    kpIntertwiningSelectedFactor D hA (P S) f ν w a x y =
      ∑ k ∈ s, c k * ∏ q : P S, kpIntertwiningLocalFactor D hA ν w a x q.val (e k q)
        (fun i : I(w) => kpAdeleEval q.val (y i)) := by
  let z := a * kpIntertwiningUnipotentFamily D hA w y * x
  let t (q : P S) := z q.val
  have hz : D.restrictIn (P S : Set V) z = padPlaces D (P S) t := by
    apply RestrictedProduct.ext
    intro q
    by_cases hq : q ∈ P S
    · rw [restrictIn_apply_of_mem z hq, padPlaces_apply_mem D t ⟨q, hq⟩]
    · rw [restrictIn_apply_of_notMem z hq, padPlaces_apply_notMem D t hq]
  have hsel : kpIntertwiningSelectedFactor D hA (P S) f ν w a x y =
      flatBorelFamily p f ν (D.coverMap (padPlaces D (P S) t)) := by
    rw [← hz]
    simp only [kpIntertwiningSelectedFactor, z, map_mul, restrictIn_kpIntertwiningUnipotentFamily]
  have h₁ (q : {q // q ∉ P S}) : Φ q.val (padPlaces D (P S) t q.val) = 1 := by
    rw [padPlaces_apply_notMem D t q.property, hΦ _ q.property]
  rw [hsel, flatBorelFamily_eq_borelIwasawaHeightCharacter, kpSelectedPaddedHeight, hf]
  simp_rw [h₁, finprod_one, mul_one, padPlaces_apply_mem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [t, z, RestrictedProduct.mul_apply, kpIntertwiningUnipotentFamily_apply_coordinates,
    kpIntertwiningLocalFactor]
  rfl

set_option maxHeartbeats 2000000 in
/-- The selected integral of a finite tensor sum is the sum of products of
its local intertwining integrals, scaled by inverse covolume per inversion. -/
theorem kpSetIntegralSelectedTensor {ι : Type v} (s : Finset ι) (c : ι → ℂ)
    (S : Finset (FinitePlace K)) (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (hfin : ∀ v : S, μfin v.val (v.val.adicCompletionIntegers K) = 1)
    (f : G → ℂ) (e : ι → ∀ q : P S, E q.val → ℂ)
    (Φ : ∀ q, E q → ℂ) (hΦ : ∀ q ∉ P S, Φ q 1 = 1)
    (hf : ∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      (∑ k ∈ s, c k * ∏ q : P S, e k q (z q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val))
    (ν : Fin r → ℂ) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers)
    (hint : ∀ k ∈ s, ∀ q : P S, Integrable (kpIntertwiningLocalFactor D hA ν w a x q.val (e k q))
      (Measure.pi fun _ : I(w) => kpSelectedCoverHaar μfin q.val)) :
    (∫ y in integralOutside I(w) S, kpIntertwiningSelectedFactor D hA (P S) f ν w a x y
        ∂(Measure.pi fun _ : I(w) => μ)) =
      (((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card I(w) : ℝ) : ℂ) *
        ∑ k ∈ s, c k * ∏ q : P S, ∫ X, kpIntertwiningLocalFactor D hA ν w a x q.val (e k q) X
          ∂(Measure.pi fun _ : I(w) => kpSelectedCoverHaar μfin q.val) := by
  let ρ (q : P S) := Measure.pi fun _ : I(w) => kpSelectedCoverHaar μfin q.val
  let J (k : ι) (q : P S) := kpIntertwiningLocalFactor D hA ν w a x q.val (e k q)
  let Y := ∀ q : P S, I(w) → F q.val
  let B (b : Y) := ∑ k ∈ s, c k * ∏ q : P S, J k q (b q)
  let C (y : I(w) → Adeles K) : Y := fun q i => kpAdeleEval q.val (y i)
  have hC : Measurable C := Measurable.of_eval fun q => Measurable.of_eval fun i =>
    (continuous_kpAdeleEval q.val).measurable.comp (measurable_pi_apply i)
  let : ∀ q : P S, SigmaFinite (kpSelectedCoverHaar μfin q.val) := fun q =>
    sigmaFinite_kpSelectedCoverHaar μfin q.val
  let : ∀ q : P S, SigmaFinite (ρ q) := fun q => inferInstanceAs (SigmaFinite
    (Measure.pi fun _ : I(w) => kpSelectedCoverHaar μfin q.val))
  have hterm (k) (hk : k ∈ s) :
      Integrable (fun b : Y => c k * ∏ q : P S, J k q (b q)) (Measure.pi ρ) :=
    (Integrable.fintype_prod_dep fun q => hint k hk q).const_mul _
  have hB : Integrable B (Measure.pi ρ) := integrable_finsetSum s hterm
  have heq (y : I(w) → Adeles K) :
      kpIntertwiningSelectedFactor D hA (P S) f ν w a x y = B (C y) :=
    selectedFactor_eq_tensorSum D hA s c S f e Φ hΦ hf ν w a x y
  have hmap := map_selectedCoverProductHaar μfin S I(w) μ hμ hfin
  change ((Measure.pi fun _ : I(w) => μ).restrict (integralOutside I(w) S)).map C = _ at hmap
  have hBC : AEStronglyMeasurable B
      (((Measure.pi fun _ : I(w) => μ).restrict (integralOutside I(w) S)).map C) := by
    rw [hmap]
    exact hB.aestronglyMeasurable.smul_measure (_ : ENNReal)
  simp_rw [heq]
  rw [← integral_map hC.aemeasurable hBC, hmap, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal kpSelectedPlaceCovolume_pos.le, Complex.real_smul]
  congr 1
  change (∫ b : Y, ∑ k ∈ s, c k * ∏ q : P S, J k q (b q) ∂Measure.pi ρ) = _
  rw [integral_finsetSum s hterm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun q => J k q)]

end Langlands.KazhdanPatterson
