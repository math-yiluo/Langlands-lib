import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationSum
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity

/-!
# The Jacquet integrals of separating sections

This module evaluates the Jacquet integrals `Λ_S(η, f)`, the adelic analogue of the local Jacquet
integrals `λ_η` of §I.3 of Kazhdan and Patterson (*Metaplectic forms*, p. 74), for the separating
sections built from `kpSeparationFactor`. The place-set setting is that of §II.2, pp. 118–119.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open Filter _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

section Positivity

/-- **Positivity of a twisted integral.** Let `G ≥ 0` on a measurable set `s`, and let `χ` have
real part at least `1 / 2` wherever `G` does not vanish on `s`, and let both `G χ` and `G` be
integrable on `s`. If `G` is at least `c > 0` on a measurable subset `t` of `s` of positive finite
measure, then `∫_s G χ ≠ 0`: its real part is at least `∫_s G / 2 ≥ c ν(t) / 2`. -/
theorem setIntegral_ne_zero_of_re_ge {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s t : Set X} {G : X → ℝ} {χ : X → ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hts : t ⊆ s) (hG : ∀ x ∈ s, 0 ≤ G x) (hχ : ∀ x ∈ s, G x ≠ 0 → 1 / 2 ≤ (χ x).re)
    (hint : IntegrableOn (fun x => (G x : ℂ) * χ x) s ν) (hGint : IntegrableOn G s ν)
    (ht0 : 0 < ν t) (htf : ν t ≠ ⊤) {c : ℝ} (hc : 0 < c) (hGt : ∀ x ∈ t, c ≤ G x) :
    ∫ x in s, (G x : ℂ) * χ x ∂ν ≠ 0 := by
  intro h0
  have hre : ∫ x in s, ((G x : ℂ) * χ x).re ∂ν = 0 := by
    have := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    rw [this, h0, Complex.zero_re]
  have h1 : ∫ x in s, G x / 2 ∂ν ≤ ∫ x in s, ((G x : ℂ) * χ x).re ∂ν := by
    refine setIntegral_mono_on (hGint.div_const 2) hint.re hs fun x hx => ?_
    rw [Complex.re_ofReal_mul]
    by_cases hx0 : G x = 0
    · rw [hx0]
      simp
    · nlinarith [hG x hx, hχ x hx hx0]
  have h2 : ∫ x in t, G x / 2 ∂ν ≤ ∫ x in s, G x / 2 ∂ν :=
    setIntegral_mono_set (hGint.div_const 2)
      ((ae_restrict_iff' hs).mpr (Eventually.of_forall fun x hx =>
        div_nonneg (hG x hx) zero_le_two))
      (Eventually.of_forall hts)
  have h3 : c / 2 * ν.real t ≤ ∫ x in t, G x / 2 ∂ν :=
    setIntegral_ge_of_const_le_real ht htf (fun x hx => by linarith [hGt x hx])
      ((hGint.mono_set hts).div_const 2)
  have h4 : 0 < c / 2 * ν.real t :=
    mul_pos (by linarith) (ENNReal.toReal_pos ht0.ne' htf)
  linarith

/-- **Nonvanishing of a twisted integral over an open set.** Let `Φ` and `χ` be continuous, `Φ`
real and nonnegative on an open set `s`, nonzero at a point `x₀ ∈ s`, vanishing on `s` outside a
compact set `C`, and let `Re χ ≥ 1 / 2` wherever `Φ` does not vanish on `s`. For a measure that is
positive on open sets and finite on compact sets, `∫_s Φ χ ≠ 0`. -/
theorem setIntegral_mul_ne_zero_of_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [ν.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] {s C : Set X} (hs : IsOpen s) {x₀ : X} (hx₀ : x₀ ∈ s)
    {Φ χ : X → ℂ} (hΦ : Continuous Φ) (hχ : Continuous χ)
    (hreal : ∀ x ∈ s, (Φ x).im = 0 ∧ 0 ≤ (Φ x).re) (hΦ0 : Φ x₀ ≠ 0) (hC : IsCompact C)
    (hsupp : ∀ x ∈ s, Φ x ≠ 0 → x ∈ C) (hre : ∀ x ∈ s, Φ x ≠ 0 → 1 / 2 ≤ (χ x).re) :
    ∫ x in s, Φ x * χ x ∂ν ≠ 0 := by
  have hΦG : ∀ x ∈ s, Φ x = ((Φ x).re : ℂ) := fun x hx =>
    Complex.ext (by simp) (by simp [(hreal x hx).1])
  rw [setIntegral_congr_fun hs.measurableSet (fun x hx => by rw [hΦG x hx])]
  have hG0 : 0 < (Φ x₀).re := by
    refine lt_of_le_of_ne (hreal x₀ hx₀).2 fun h => hΦ0 ?_
    rw [hΦG x₀ hx₀, ← h, Complex.ofReal_zero]
  have hre0 : ∀ x ∈ s, (Φ x).re ≠ 0 → Φ x ≠ 0 := fun x _ h h0 => h (by rw [h0, Complex.zero_re])
  have hdiff : ∀ x ∈ s, x ∉ C → (Φ x).re = 0 := fun x hx hxC => by
    by_contra h
    exact hxC (hsupp x hx (hre0 x hx h))
  set c := (Φ x₀).re / 2 with hc
  let t := s ∩ {x | c < (Φ x).re}
  have ht : IsOpen t := hs.inter (isOpen_lt continuous_const (Complex.continuous_re.comp hΦ))
  have htx : x₀ ∈ t := ⟨hx₀, show c < (Φ x₀).re by linarith⟩
  have htC : t ⊆ C := fun x hx => by
    by_contra hxC
    have h1 := hdiff x hx.1 hxC
    have h2 : c < (Φ x).re := hx.2
    linarith
  have hcont : Continuous fun x => ((Φ x).re : ℂ) * χ x :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hΦ)).mul hχ
  have hint : IntegrableOn (fun x => ((Φ x).re : ℂ) * χ x) s ν :=
    (hcont.continuousOn.integrableOn_compact hC).of_forall_sdiff_eq_zero hs.measurableSet
      fun x hx => by rw [hdiff x hx.1 hx.2, Complex.ofReal_zero, zero_mul]
  have hGint : IntegrableOn (fun x => (Φ x).re) s ν :=
    ((Complex.continuous_re.comp hΦ).continuousOn.integrableOn_compact hC).of_forall_sdiff_eq_zero
      hs.measurableSet fun x hx => hdiff x hx.1 hx.2
  exact setIntegral_ne_zero_of_re_ge hs.measurableSet ht.measurableSet Set.inter_subset_left
    (fun x hx => (hreal x hx).2) (fun x hx hx0 => hre x hx (hre0 x hx hx0)) hint hGint
    (ht.measure_pos ν ⟨x₀, htx⟩) ((measure_mono htC).trans_lt hC.measure_lt_top).ne
    (half_pos hG0) fun x hx => hx.2.le

end Positivity

section Character

variable {R : Type*} [AddCommGroup R]

/-- `‖ψ(∑ tᵢ) - 1‖ ≤ ∑ ‖ψ(tᵢ) - 1‖` for a character `ψ` with values in the unit circle. -/
theorem norm_addChar_sum_sub_one_le {ι : Type*} (ψ : AddChar R Circle) (s : Finset ι)
    (t : ι → R) :
    ‖((ψ (∑ i ∈ s, t i) : Circle) : ℂ) - 1‖ ≤ ∑ i ∈ s, ‖((ψ (t i) : Circle) : ℂ) - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul]
    have hx : ‖((ψ (t a) : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    calc ‖((ψ (t a) : Circle) : ℂ) * ((ψ (∑ i ∈ s, t i) : Circle) : ℂ) - 1‖
        = ‖((ψ (t a) : Circle) : ℂ) * (((ψ (∑ i ∈ s, t i) : Circle) : ℂ) - 1) +
            (((ψ (t a) : Circle) : ℂ) - 1)‖ := by congr 1; ring
      _ ≤ ‖((ψ (t a) : Circle) : ℂ) * (((ψ (∑ i ∈ s, t i) : Circle) : ℂ) - 1)‖ +
            ‖((ψ (t a) : Circle) : ℂ) - 1‖ := norm_add_le _ _
      _ = ‖((ψ (∑ i ∈ s, t i) : Circle) : ℂ) - 1‖ + ‖((ψ (t a) : Circle) : ℂ) - 1‖ := by
          rw [norm_mul, hx, one_mul]
      _ ≤ _ := by linarith

/-- If `‖ψ(-X_{ij}) - 1‖ ≤ δ` for all entries and `r² δ ≤ 1 / 2`, then the real part of
`ψ(-∑ᵢ X_{i,i+1})` is at least `1 / 2`. -/
theorem re_addChar_neg_simpleRootEntrySum_ge {r : ℕ} (ψ : AddChar R Circle) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : (r : ℝ) * r * δ ≤ 1 / 2) (X : Matrix (Fin r) (Fin r) R)
    (hX : ∀ i j, ‖((ψ (-X i j) : Circle) : ℂ) - 1‖ ≤ δ) :
    1 / 2 ≤ ((ψ (-simpleRootEntrySum X) : Circle) : ℂ).re := by
  have hsum : -simpleRootEntrySum X =
      ∑ i : Fin r, ∑ j : Fin r, -(if (j : ℕ) = i + 1 then X i j else 0) := by
    simp only [simpleRootEntrySum, Finset.sum_neg_distrib]
  have hterm : ∀ i j : Fin r,
      ‖((ψ (-(if (j : ℕ) = i + 1 then X i j else 0)) : Circle) : ℂ) - 1‖ ≤ δ := by
    intro i j
    split_ifs
    · exact hX i j
    · simpa using hδ0
  have h1 : ‖((ψ (-simpleRootEntrySum X) : Circle) : ℂ) - 1‖ ≤ r * r * δ := by
    rw [hsum]
    refine (norm_addChar_sum_sub_one_le ψ _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
      (norm_addChar_sum_sub_one_le ψ _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)) ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h2 := Complex.abs_re_le_norm (((ψ (-simpleRootEntrySum X) : Circle) : ℂ) - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_le.mp h2).1]

end Character

section Boxes

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- **Boxes in the restricted product of the completions.** Every neighbourhood of `0` in
`Πʳ_v [K_v, O_v]` contains a box: there are a finite set `T` of places and neighbourhoods `U v`
of `0` such that every `x` with `x_v ∈ U v` for `v ∈ T` and `x_v ∈ O_v` for `v ∉ T` lies in the
neighbourhood. -/
theorem exists_finset_box_subset_of_mem_nhds_zero {𝒰 : Set (KPNumberFieldRestrictedAdeles (K := K))}
    (h : 𝒰 ∈ 𝓝 0) :
    ∃ T : Finset V, ∃ U : ∀ v, Set (F v), (∀ v, U v ∈ 𝓝 (0 : F v)) ∧
      ∀ x : KPNumberFieldRestrictedAdeles (K := K), (∀ v ∈ T, x v ∈ U v) →
        (∀ v ∉ T, x v ∈ O v) → x ∈ 𝒰 := by
  have hO := isOpen_kpNumberFieldIntegralRings (K := K)
  have h0 : (0 : KPNumberFieldRestrictedAdeles (K := K)) =
      RestrictedProduct.structureMap F (fun v => O v) cofinite 0 := rfl
  rw [h0, RestrictedProduct.nhds_eq_map_structureMap hO 0, Filter.mem_map, nhds_pi,
    Filter.mem_pi'] at h
  obtain ⟨I, t, ht, hsub⟩ := h
  refine ⟨I, fun v => Subtype.val '' t v, fun v => ?_, fun x hT hnT => ?_⟩
  · exact (hO v).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (ht v)
  · have hx : ∀ v, x v ∈ O v := fun v => by
      by_cases hv : v ∈ I
      · obtain ⟨y, -, hy⟩ := hT v hv
        rw [← hy]
        exact y.2
      · exact hnT v hv
    have hxy : RestrictedProduct.structureMap F (fun v => O v) cofinite
        (fun v => ⟨x v, hx v⟩) = x := rfl
    rw [← hxy]
    apply hsub
    intro v hv
    obtain ⟨z, hz, hzx⟩ := hT v hv
    show (⟨x v, hx v⟩ : O v) ∈ t v
    rwa [show (⟨x v, hx v⟩ : O v) = z from Subtype.ext hzx.symm]

/-- **Boxes in the adeles.** Every neighbourhood of `0` in `𝔸_K` contains the adeles whose
components lie in given neighbourhoods `U v` of `0` at the places of a finite set `T` and in
`O_v` at the other places. -/
theorem exists_finset_kpAdeleEval_box_subset {𝒰 : Set (Adeles K)} (h : 𝒰 ∈ 𝓝 0) :
    ∃ T : Finset V, ∃ U : ∀ v, Set (F v), (∀ v, U v ∈ 𝓝 (0 : F v)) ∧
      ∀ y : Adeles K, (∀ v ∈ T, kpAdeleEval v y ∈ U v) → (∀ v ∉ T, kpAdeleEval v y ∈ O v) →
        y ∈ 𝒰 := by
  have h0 : kpNumberFieldAdeleHomeomorph (0 : KPNumberFieldRestrictedAdeles (K := K)) = 0 :=
    map_zero (kpNumberFieldAdeleEquiv (K := K))
  have h' : kpNumberFieldAdeleHomeomorph ⁻¹' 𝒰 ∈
      𝓝 (0 : KPNumberFieldRestrictedAdeles (K := K)) := by
    apply kpNumberFieldAdeleHomeomorph.continuous.continuousAt.preimage_mem_nhds
    rwa [h0]
  obtain ⟨T, U, hU, hbox⟩ := exists_finset_box_subset_of_mem_nhds_zero h'
  refine ⟨T, U, hU, fun y hT hnT => ?_⟩
  have hy := hbox ((kpNumberFieldAdeleEquiv (K := K)).symm y) hT hnT
  rwa [Set.mem_preimage, show kpNumberFieldAdeleHomeomorph
    ((kpNumberFieldAdeleEquiv (K := K)).symm y) = y from
      (kpNumberFieldAdeleEquiv (K := K)).apply_symm_apply y] at hy

end Boxes

section Vanishing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}
  {χ : A →* ℂˣ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- **Local separation at the places of `S`.** If the separating vector does not vanish at the
image of `a' b⁻¹ x`, with `a'` in the torus preimages, `b_v = w_v` and `x_v ∈ Ñ_v` at the places
of `S`, then `e_v⁻¹ a'_v ∈ H v` at every place `v ∈ S`. -/
theorem mem_of_restrictedTensor_kpSeparationFactor_ne_zero
    (hF : D.IsGenuineLocalFactors χ (kpSeparationFactor D hA hH hB ω' S e wt φ))
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {a' b x : D.RestrictedLocalCovers} (hb : ∀ v ∈ S, wt v = b v)
    (ha' : ∀ v, a' v ∈ kpLocalTorusPreimage D v)
    (hx : ∀ v ∈ S, x v ∈ kpLocalLiftedUnipotent D hA v)
    (hne : D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)
      (D.coverMap (a' * b⁻¹ * x)) ≠ 0) {v : V} (hv : v ∈ S) :
    ((e v : E v))⁻¹ * a' v ∈ H v := by
  rw [hF.restrictedTensor_coverMap] at hne
  have hv0 : kpSeparationFactor D hA hH hB ω' S e wt φ v ((a' * b⁻¹ * x) v) ≠ 0 := fun h0 =>
    hne (finprod_eq_zero _ v h0 (hF.hasFiniteMulSupport _))
  rw [kpSeparationFactor_of_mem hv] at hv0
  have hval : (a' * b⁻¹ * x) v = a' v * (wt v)⁻¹ * x v := by
    rw [hb v hv]
    rfl
  rw [hval] at hv0
  exact mem_of_kpLocalCellFactor_ne_zero
    (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH) (hw v hv) (e v).2 (ha' v)
    (hx v hv) hv0

/-- **Global separation of the cosets.** Let `η = D.coverMap a` with `e_v = a_v`, and let `a'`
lie in the torus preimages, with `a_v, a'_v` in the lifted levels and `L_v ∩ H̃_v ⊆ H v` at the
places outside `S`. If the separating vector does not vanish at the image of `a' b⁻¹ x` as in
`mem_of_restrictedTensor_kpSeparationFactor_ne_zero`, then `D.coverMap a'` lies in the coset
`(H̃_{*,𝔸} ∩ G̃_𝔸(S)) η`. -/
theorem exists_mul_eq_of_restrictedTensor_kpSeparationFactor_ne_zero
    (hF : D.IsGenuineLocalFactors χ (kpSeparationFactor D hA hH hB ω' S e wt φ))
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    (hLH : ∀ v ∉ S, ∀ z ∈ kpLocalTorusPreimage D v, z ∈ L v → z ∈ H v)
    {a a' b x : D.RestrictedLocalCovers} (he : ∀ v, (e v : E v) = a v)
    (haL : ∀ v ∉ S, a v ∈ L v) (hb : ∀ v ∈ S, wt v = b v)
    (ha' : ∀ v, a' v ∈ kpLocalTorusPreimage D v) (ha'L : ∀ v ∉ S, a' v ∈ L v)
    (hx : ∀ v ∈ S, x v ∈ kpLocalLiftedUnipotent D hA v)
    (hne : D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)
      (D.coverMap (a' * b⁻¹ * x)) ≠ 0) :
    ∃ h ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S, D.coverMap a' = h * D.coverMap a := by
  have ha : ∀ v, a v ∈ kpLocalTorusPreimage D v := fun v => he v ▸ (e v).2
  have hH' : ∀ v, (a' * a⁻¹) v ∈ H v := by
    intro v
    change a' v * (a v)⁻¹ ∈ H v
    by_cases hv : v ∈ S
    · have h1 := mem_of_restrictedTensor_kpSeparationFactor_ne_zero hF hw hb ha' hx hne hv
      rw [he v] at h1
      have h2 := (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH).conj_mem
        (ha v) h1
      rwa [show a v * ((a v)⁻¹ * a' v) * (a v)⁻¹ = a' v * (a v)⁻¹ by group] at h2
    · exact hLH v hv _ (mul_mem (ha' v) (inv_mem (ha v)))
        (mul_mem (ha'L v hv) (inv_mem (haL v hv)))
  refine ⟨D.coverMap (a' * a⁻¹), ⟨Subgroup.mem_map.mpr ⟨a' * a⁻¹, hH', rfl⟩,
    (mem_kpPlaceSetCover_iff D S _).mpr ⟨a' * a⁻¹, fun v hv => ?_, rfl⟩⟩, ?_⟩
  · exact mul_mem (ha'L v hv) (inv_mem (haL v hv))
  · rw [← map_mul, inv_mul_cancel_right]

end Vanishing

section VanishingIntegral

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}
  {χ : A →* ℂˣ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- **The Jacquet integrals vanish off the coset.** Let `η = D.coverMap a` with `e_v = a_v`,
`a_v ∈ L_v` outside `S`, `σ(P_{w₀}) = D.coverMap b` with `w_v = b_v` at the places of `S`, and
`L_v ∩ H̃_v ⊆ H v` outside `S`. For every `η' ∈ H̃_𝔸(S)` outside `(H̃_{*,𝔸} ∩ G̃_𝔸(S)) η` the
integrand of `Λ_S(η', f_ν)` vanishes identically, for the separating vector `f` and every
`ν ∈ ℂʳ`; so does the integral. -/
theorem kpPlaceSetWhittakerIntegral_flatBorelFamily_kpSeparationFactor_eq_zero
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (ψ : AddChar (Adeles K) Circle)
    (hF : D.IsGenuineLocalFactors χ (kpSeparationFactor D hA hH hB ω' S e wt φ))
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    (hLH : ∀ v ∉ S, ∀ z ∈ kpLocalTorusPreimage D v, z ∈ L v → z ∈ H v)
    {a b : D.RestrictedLocalCovers} (he : ∀ v, (e v : E v) = a v) (haL : ∀ v ∉ S, a v ∈ L v)
    (hb : ∀ v ∈ S, wt v = b v)
    (hσb : σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm) = D.coverMap b)
    {η' : D.cocycle.Extension} (hη' : η' ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)
    (hne : ∀ h ∈ kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S, η' ≠ h * D.coverMap a)
    (ν : Fin r → ℂ) :
    (letI := D.adelicTopology;
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S : Set D.cocycle.Extension)
        (flatBorelFamily (kpNumberFieldAdelicProjection D)
          (D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)) ν) η') = 0 := by
  let := D.adelicTopology
  obtain ⟨a', ha'L, rfl⟩ := (mem_kpPlaceSetCover_iff D S η').mp hη'.2
  have ha' := (coverMap_mem_kpAdelicTorusPreimage_iff D a').mp hη'.1
  unfold kpPlaceSetWhittakerIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun Y _ => ?_
  rw [borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily D hA, hσb, flatBorelFamily]
  by_contra h0
  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h0).1).2
  rw [← map_inv, ← map_mul, ← map_mul] at h1
  obtain ⟨h, hh, heq⟩ := exists_mul_eq_of_restrictedTensor_kpSeparationFactor_ne_zero hF hw hLH
    he haL hb ha' ha'L (fun v _ => ⟨_, rfl⟩) h1
  exact hne h hh heq

end VanishingIntegral

section Continuity

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The simple root sum of the coordinates of `N_w(𝔸_K)` is continuous. -/
theorem continuous_simpleRootEntrySum_weylInversionMatrix (w : Equiv.Perm (Fin r)) :
    Continuous fun Y : permutationInversions r w⁻¹ → Adeles K =>
      simpleRootEntrySum (weylInversionMatrix w Y) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  simp only [weylInversionMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const

end Continuity

section Formula

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}
  {χ : A →* ℂˣ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel

/-- If the lift of an adelic unipotent matrix by the canonical local lifts lies in `G̃_𝔸(S)`, its
components outside `S` lie in the lifted levels. -/
theorem kpRestrictedUpperUnipotentFamily_mem_liftedLevel (u : upperUnipotent r (Adeles K))
    (hu : D.coverMap (kpRestrictedUpperUnipotentFamily D hA u) ∈ kpPlaceSetCover D S) {v : V}
    (hv : v ∉ S) : kpRestrictedUpperUnipotentFamily D hA u v ∈ L v := by
  obtain ⟨m, hm, hmeq⟩ := (mem_kpPlaceSetCover_iff D S _).mp hu
  have h1 : kpAdelicGLEval r v u.val = q v (m v) := by
    change kpAdelicGLEval r v u.val = (m v).right
    rw [← kpAdelicGLEval_projection_coverMap D m v, hmeq,
      ← kpRestrictedUpperUnipotentLift_apply,
      kpNumberFieldAdelicProjection_kpRestrictedUpperUnipotentLift]
  apply kpLocalUpperUnipotentLift_mem_liftedLevel_of_mem D hA v
  rw [kpUpperUnipotentEval_val, h1]
  exact ((D.mem_liftedLevel_iff v _).mp (hm v hv)).2

/-- **The separating vector along `a b⁻¹ x`.** With `e_v = a_v`, `w_v = b_v` and `x_v ∈ Ñ_v` at
the places of `S`, and `a_v, b_v, x_v` in the lifted levels outside `S`, the separating vector at
the image of `a b⁻¹ x` is `∏_{v ∈ S} φ_v(w_v⁻¹ x_v w_v)`. -/
theorem restrictedTensor_kpSeparationFactor_coverMap_eq_prod
    (hF : D.IsGenuineLocalFactors χ (kpSeparationFactor D hA hH hB ω' S e wt φ))
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlam : ∀ v ∉ S, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {a b x : D.RestrictedLocalCovers} (he : ∀ v, (e v : E v) = a v) (haL : ∀ v ∉ S, a v ∈ L v)
    (hb : ∀ v ∈ S, wt v = b v) (hbL : ∀ v ∉ S, b v ∈ L v)
    (hx : ∀ v ∈ S, x v ∈ kpLocalLiftedUnipotent D hA v) (hxL : ∀ v ∉ S, x v ∈ L v) :
    D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ) (D.coverMap (a * b⁻¹ * x)) =
      ∏ v ∈ S, φ v ((wt v)⁻¹ * x v * wt v) := by
  rw [hF.restrictedTensor_coverMap, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_]
  · refine Finset.prod_congr rfl fun v hv => ?_
    rw [kpSeparationFactor_of_mem hv]
    change kpLocalCellFactor D v hA (H v) (wt v) (e v) _ (φ v) (a v * (b v)⁻¹ * x v) = _
    rw [← he v, ← hb v hv]
    exact kpLocalCellFactor_apply_conjugate
      (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH) (hw v hv) (hx v hv)
  · intro v hv
    by_contra hvS
    exact hv (kpSeparationFactor_liftedLevel hS hlam hvS
      (mul_mem (mul_mem (haL v hvS) (inv_mem (hbL v hvS))) (hxL v hvS)))

end Formula

section OpenCover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {r : ℕ} {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- `G̃_𝔸(S)` is open in the adelic cover when the lifted levels outside `S` are open. -/
theorem isOpen_kpPlaceSetCover
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    {S : Finset (NumberFieldPlace K)}
    (hLo : ∀ v ∉ S, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) :
    letI := D.adelicTopology; IsOpen (kpPlaceSetCover D S : Set D.cocycle.Extension) := by
  classical
  let := D.adelicTopology
  let U : ∀ v, Set (D.localCocycle v).Extension := fun v =>
    if v ∈ S then Set.univ else (D.liftedLevel v : Set (D.localCocycle v).Extension)
  have hU : ∀ v, IsOpen (U v) := fun v => by
    by_cases hv : v ∈ S
    · simp only [U, ite_eq_left hv]
      exact isOpen_univ
    · simp only [U, ite_eq_right hv]
      exact hLo v hv
  have hbox : IsOpen (RestrictedProduct.coordinateBox U : Set D.RestrictedLocalCovers) :=
    RestrictedProduct.isOpen_coordinateBox U hU (Eventually.of_forall fun v => by
      by_cases hv : v ∈ S
      · simp only [U, ite_eq_left hv]
        exact Set.subset_univ _
      · simp only [U, ite_eq_right hv]
        exact le_rfl)
  have heq : (kpPlaceSetCover D S : Set D.cocycle.Extension) =
      D.coverMap '' (RestrictedProduct.coordinateBox U : Set D.RestrictedLocalCovers) := by
    ext x
    rw [SetLike.mem_coe, mem_kpPlaceSetCover_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, fun v => ?_, rfl⟩
      by_cases hv : v ∈ S
      · simp only [U, ite_eq_left hv]
        trivial
      · simp only [U, ite_eq_right hv]
        exact hy v hv
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, fun v hv => ?_, rfl⟩
      have h := hy v
      simp only [U, ite_eq_right hv] at h
      exact h
  rw [heq]
  exact (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hbox

end OpenCover

section NonvanishingIntegral

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {hA : ∀ a : A, a ^ n = 1}
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} {hH : IsKPLocalMaximalAbelianFamily D H}
  {hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D)}
  {ω' : kpAdelicLocalProduct D H →* ℂˣ}
  {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}
  {χ : A →* ℂˣ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel

omit [NeZero n] in
/-- At a tame place the entries of the elements of the level are integral. -/
theorem mem_kpNumberFieldIntegralRings_of_mem_adelicTameLinearLevel {v : V}
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) {g : GeneralLinear r (F v)}
    (hg : g ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r v) (i j : Fin r) :
    (g : Matrix (Fin r) (Fin r) (F v)) i j ∈ O v := by
  rw [adelicTameLinearLevel, ite_eq_left hv] at hg
  exact ((GeneralLinearGroup.mem_integralSubgroup _ _ g).mp hg).1 i j

omit [NeZero n] in
/-- The unipotent matrix of the zero coordinates is the identity. -/
theorem borelMatrixUpperUnipotent_weylInversionMatrix_zero (w : Equiv.Perm (Fin r)) :
    borelMatrixUpperUnipotent
      (weylInversionMatrix w (0 : permutationInversions r w⁻¹ → Adeles K)) = 1 := by
  apply unitriangularEntryEquiv.injective
  rw [borelMatrixUpperUnipotent, Equiv.apply_symm_apply]
  funext ij
  simp [unitriangularEntryEquiv, weylInversionMatrix, Matrix.one_apply_ne (ne_of_lt ij.2)]

/-- **The Jacquet integral of the separating vector does not vanish.** Let `η = D.coverMap a` and
`σ(P_{w₀}) = D.coverMap b`, with `e_v = a_v` and `w_v = b_v` at the places of `S`, `a_v, b_v` in
the open lifted levels outside `S`, the places outside `S` tame and `λ_v` trivial on
`L_v ∩ H v` there. Let the functions `φ_v` (`v ∈ S`) be real, nonnegative and nonzero at `1`, and
let `φ_v(g) ≠ 0` force the entries above the diagonal of `q_v(w_v g w_v⁻¹)` into `Ω v`, where every
adele `y` with `y_v ∈ Ω v` on `S` and `y_v ∈ O_v` off `S` lies in a compact set `C₀` and has
`‖ψ(-y) - 1‖ ≤ δ`, `r² δ ≤ 1 / 2`. Then `Λ_S(η, f) ≠ 0` for the separating vector `f`, if `f` is
continuous and `μ` is a Haar measure: on `G̃_𝔸(S)` the integrand is
`∏_{v ∈ S} φ_v(w_v⁻¹ ñ_v(Y) w_v) ψ̄(∑ᵢ Y_{i,i+1})`, real and nonnegative in its first factor,
with compact support, and of real part `≥ 1 / 2` in the second factor on that support. -/
theorem kpPlaceSetWhittakerIntegral_kpSeparationFactor_ne_zero
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : letI : MeasurableSpace (Adeles K) := borel _; μ.IsAddHaarMeasure)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hF : D.IsGenuineLocalFactors χ (kpSeparationFactor D hA hH hB ω' S e wt φ))
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLo : ∀ v ∉ S, IsOpen (L v : Set (E v)))
    (hlam : ∀ v ∉ S, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    (hfc : letI := D.adelicTopology;
      Continuous (D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)))
    {a b : D.RestrictedLocalCovers} (he : ∀ v, (e v : E v) = a v) (haL : ∀ v ∉ S, a v ∈ L v)
    (hb : ∀ v ∈ S, wt v = b v) (hbL : ∀ v ∉ S, b v ∈ L v)
    (hσb : σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm) = D.coverMap b)
    (hφreal : ∀ v ∈ S, ∀ g, (φ v g).im = 0 ∧ 0 ≤ (φ v g).re) (hφ1 : ∀ v ∈ S, φ v 1 ≠ 0)
    {Ω : ∀ v, Set (F v)}
    (hφsupp : ∀ v ∈ S, ∀ g, φ v g ≠ 0 → ∀ i j : Fin r, i < j →
      (q v (wt v * g * (wt v)⁻¹) : Matrix (Fin r) (Fin r) (F v)) i j ∈ Ω v)
    {C₀ : Set (Adeles K)} (hC₀ : IsCompact C₀) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (r : ℝ) * r * δ ≤ 1 / 2)
    (hΩ : ∀ y : Adeles K, (∀ v ∈ S, kpAdeleEval v y ∈ Ω v) → (∀ v ∉ S, kpAdeleEval v y ∈ O v) →
      y ∈ C₀ ∧ ‖((ψ (-y) : Circle) : ℂ) - 1‖ ≤ δ) :
    (letI := D.adelicTopology;
      kpPlaceSetWhittakerIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (kpPlaceSetCover D S : Set D.cocycle.Extension)
        (D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)) (D.coverMap a)) ≠ 0 := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have : T2Space (Adeles K) := adeles_t2Space K
  have := hμ
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  set f := D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)
  let ι := permutationInversions r (Fin.revPerm (n := r))⁻¹
  let nY : (ι → Adeles K) → D.RestrictedLocalCovers := fun Y =>
    kpRestrictedUpperUnipotentFamily D hA
      (borelMatrixUpperUnipotent (weylInversionMatrix Fin.revPerm Y))
  have hñ : ∀ Y : ι → Adeles K,
      borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y) = D.coverMap (nY Y) :=
    fun Y => borelUnipotentLift_eq_coverMap_kpRestrictedUpperUnipotentFamily D hA U _
  have hform : ∀ Y : ι → Adeles K,
      borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y) ∈ kpPlaceSetCover D S →
      f (D.coverMap a * (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)) =
        ∏ v ∈ S, φ v ((wt v)⁻¹ * nY Y v * wt v) := by
    intro Y hY
    rw [hñ] at hY ⊢
    rw [hσb, ← map_inv, ← map_mul, ← map_mul]
    exact restrictedTensor_kpSeparationFactor_coverMap_eq_prod hF hS hlam hw he haL hb hbL
      (fun v _ => ⟨_, rfl⟩) (fun v hv => kpRestrictedUpperUnipotentFamily_mem_liftedLevel _ hY hv)
  have hentry : ∀ (Y : ι → Adeles K) (v : V) (p : ι),
      (q v (nY Y v) : Matrix (Fin r) (Fin r) (F v)) p.1.1 p.1.2 = kpAdeleEval v (Y p) := by
    rintro Y v ⟨⟨i, j⟩, hp⟩
    have hij := ((mem_permutationInversions_iff _ _ _).mp hp).1
    simp only [nY, kpRestrictedUpperUnipotentFamily_apply, projection_kpLocalUpperUnipotentLift,
      kpUpperUnipotentEval_val, kpAdelicGLEval_apply_val]
    congr 1
    rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv_symm_apply_upper _ hij]
    simp only [weylInversionMatrix, Matrix.of_apply]
    exact dite_eq_left hp
  have hsupp : ∀ Y : ι → Adeles K,
      borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y) ∈ kpPlaceSetCover D S →
      f (D.coverMap a * (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)) ≠ 0 →
      ∀ p : ι, Y p ∈ C₀ ∧ ‖((ψ (-Y p) : Circle) : ℂ) - 1‖ ≤ δ := by
    intro Y hY hne p
    rw [hform Y hY] at hne
    have hp := ((mem_permutationInversions_iff _ _ _).mp p.2).1
    apply hΩ
    · intro v hv
      have h1 := hφsupp v hv _ (Finset.prod_ne_zero_iff.mp hne v hv) p.1.1 p.1.2 hp
      rwa [show wt v * ((wt v)⁻¹ * nY Y v * wt v) * (wt v)⁻¹ = nY Y v by group, hentry] at h1
    · intro v hv
      rw [← hentry Y v p]
      have hL := kpRestrictedUpperUnipotentFamily_mem_liftedLevel _ (hñ Y ▸ hY) hv
      exact mem_kpNumberFieldIntegralRings_of_mem_adelicTameLinearLevel (hS v hv)
        ((D.mem_liftedLevel_iff v _).mp hL).2 _ _
  have hcontñ := continuous_borelUnipotentLift_weylInversionMatrix U (Fin.revPerm (n := r))
  have hñ0 : borelUnipotentLift U (weylInversionMatrix Fin.revPerm (0 : ι → Adeles K)) = 1 := by
    rw [hñ]
    simp only [nY, borelMatrixUpperUnipotent_weylInversionMatrix_zero, map_one]
  unfold kpPlaceSetWhittakerIntegral
  refine setIntegral_mul_ne_zero_of_continuous (x₀ := 0) (C := Set.univ.pi fun _ => C₀)
    ((isOpen_kpPlaceSetCover hOpen hLo).preimage hcontñ)
    (show borelUnipotentLift U (weylInversionMatrix Fin.revPerm (0 : ι → Adeles K)) ∈
      kpPlaceSetCover D S by rw [hñ0]; exact (kpPlaceSetCover D S).one_mem)
    (hfc.comp (continuous_const.mul hcontñ))
    (continuous_subtype_val.comp (hψ.comp
      (continuous_simpleRootEntrySum_weylInversionMatrix _).neg))
    (fun Y hY => ?_) ?_ (isCompact_univ_pi fun _ => hC₀)
    (fun Y hY hne => Set.mem_univ_pi.mpr fun p => (hsupp Y hY hne p).1) (fun Y hY hne => ?_)
  · rw [hform Y hY]
    refine Finset.prod_induction _ (fun z : ℂ => z.im = 0 ∧ 0 ≤ z.re) (fun x y hx hy => ?_)
      (by simp) fun v hv => hφreal v hv _
    rw [Complex.mul_im, Complex.mul_re, hx.1, hy.1]
    constructor
    · ring
    · nlinarith [hx.2, hy.2]
  · rw [hform 0 (by rw [hñ0]; exact (kpPlaceSetCover D S).one_mem)]
    refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
    simpa [nY, borelMatrixUpperUnipotent_weylInversionMatrix_zero] using hφ1 v hv
  · refine re_addChar_neg_simpleRootEntrySum_ge ψ hδ0 hδ _ fun i j => ?_
    by_cases hij : (i, j) ∈ permutationInversions r (Fin.revPerm (n := r))⁻¹
    · simpa [weylInversionMatrix, hij] using (hsupp Y hY hne ⟨(i, j), hij⟩).2
    · simpa [weylInversionMatrix, hij] using hδ0

end NonvanishingIntegral

end Langlands.KazhdanPatterson
