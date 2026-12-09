import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Evaluation against the kernel of the long intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField MeasureTheory Filter
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K)

local notation "E" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "F" => placeCompletion K v
local notation "W" => permutationInversions r (Fin.revPerm (n := r))⁻¹
local notation "U" => kpLocalLiftedUnipotent D hA v
local notation "T" => kpLocalTorusPreimage D v
local notation:max "N" Y:max =>
  kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y)
local notation "w₀" => sectionMap (D.localCocycle v)
  (GroupScheme.GeneralLinear.permGL F (Fin.revPerm (n := r)))

variable {H : Subgroup (D.localCocycle v).Extension} {χ : H →* ℂˣ}

/-- Triviality on the integral torus makes the local spherical section an induced function. -/
theorem kpLocalSphericalVector_mem_kpLocalInducedFunctions
    [TopologicalSpace (D.localCocycle v).Extension]
    (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ T)
    (hχ : ∀ m : H, (m : E) ∈ D.liftedLevel v → χ m = 1)
    (hOpen : IsOpen (D.liftedLevel v : Set E)) :
    kpLocalSphericalVector D hA v H χ ∈ kpLocalInducedFunctions D hA v H χ := by
  constructor
  · intro m u g hu
    simpa only [Subgroup.coe_one, mul_one] using
      kpLocalSphericalVector_mul D hA v χ hv hH hχ m ⟨u, hu⟩ 1 g
  · refine ⟨D.liftedLevel v, hOpen, fun g k hk => ?_⟩
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
      kpLocalSphericalVector_mul D hA v χ hv hH hχ 1 1 ⟨k, hk⟩ g

private theorem mem_kpLocalInducedFunctions_sub_smul
    [TopologicalSpace (D.localCocycle v).Extension] {f e : E → ℂ}
    (hf : f ∈ kpLocalInducedFunctions D hA v H χ)
    (he : e ∈ kpLocalInducedFunctions D hA v H χ) (t : ℂ) :
    (fun g => f g - t * e g) ∈ kpLocalInducedFunctions D hA v H χ := by
  obtain ⟨hf, P, hP, hPf⟩ := hf
  obtain ⟨he, Q, hQ, hQe⟩ := he
  constructor
  · intro m u g hu
    simp only [hf m u g hu, he m u g hu]
    ring
  · refine ⟨P ⊓ Q, hP.inter hQ, fun g k hk => ?_⟩
    change f (g * k) - t * e (g * k) = f g - t * e g
    rw [hPf g k hk.1, hQe g k hk.2]

private local instance : MeasurableSpace F := borel F

local notation:max "μN" μ:max => (Measure.pi (fun _ : W => μ))
local notation:max "ξ" ψ:max Y:max =>
  ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)

/-- When the long image of `f` is `t` times that of `e`, a comparison section `e` whose Jacquet
value is the identity torus coordinate gives the evaluation of every kernel coefficient.
The long integrals and the Jacquet integrals of the comparison section are integrable. -/
theorem kpLocalSphericalWhittaker_of_comparisonSection
    [TopologicalSpace (D.localCocycle v).Extension]
    (μ : @Measure (placeCompletion K v) (borel (placeCompletion K v)))
    (ψ : AddChar (placeCompletion K v) Circle)
    (hQ : Finite (Quotient (QuotientGroup.rightRel (H.subgroupOf T))))
    {f e : E → ℂ} (hf : f ∈ kpLocalInducedFunctions D hA v H χ)
    (he : e ∈ kpLocalInducedFunctions D hA v H χ) (t : ℂ)
    (hIf : ∀ g : E, Integrable (fun Y : W → F => f (w₀⁻¹ * N Y * g)) (μN μ))
    (hIe : ∀ g : E, Integrable (fun Y : W → F => e (w₀⁻¹ * N Y * g)) (μN μ))
    (hξ : AEStronglyMeasurable (fun Y : W → F => ξ ψ Y) (μN μ))
    (hJe : ∀ u : T, Integrable (fun Y : W → F => e (u.val * w₀⁻¹ * N Y) * ξ ψ Y) (μN μ))
    (hI : ∀ g, kpLocalLongIntertwiningIntegral D hA v μ f g =
      t * kpLocalLongIntertwiningIntegral D hA v μ e g)
    (hJ₁ : ∀ (u : T) (hu : u.val ∈ H),
      kpLocalJacquetIntegral D hA v μ ψ e u.val = (χ ⟨u.val, hu⟩ : ℂ))
    (hJ₀ : ∀ (u : T), u.val ∉ H → kpLocalJacquetIntegral D hA v μ ψ e u.val = 0)
    (c : E → ℂ) (hc : ∀ (m : H) (u : E), u ∈ T → c (m.val * u) = (χ m : ℂ)⁻¹ * c u)
    (hker : IsKPLocalLongKernelCoefficient D hA v μ ψ H χ c) :
    ∑ᶠ x : Quotient (QuotientGroup.rightRel (H.subgroupOf T)),
      c (Quotient.out x).1 * kpLocalJacquetIntegral D hA v μ ψ f (Quotient.out x).1 = t * c 1 := by
  classical
  let Q := Quotient (QuotientGroup.rightRel (H.subgroupOf T))
  have : Finite Q := hQ
  let _ : Fintype Q := Fintype.ofFinite Q
  let x₀ : Q := Quotient.mk'' (1 : T)
  let d : E → ℂ := fun g => f g - t * e g
  have hl (g : E) : kpLocalLongIntertwiningIntegral D hA v μ d g = 0 := by
    unfold kpLocalLongIntertwiningIntegral at hI ⊢
    change (∫ Y : W → F, f (w₀⁻¹ * N Y * g) - t * e (w₀⁻¹ * N Y * g) ∂μN μ) = 0
    rw [integral_sub (hIf g) ((hIe g).const_mul t), integral_const_mul, hI, sub_self]
  have hj (u : T) : kpLocalJacquetIntegral D hA v μ ψ d u.val =
      kpLocalJacquetIntegral D hA v μ ψ f u.val -
        t * kpLocalJacquetIntegral D hA v μ ψ e u.val := by
    let a (Y : W → F) := f (u.val * w₀⁻¹ * N Y) * ξ ψ Y
    let b (Y : W → F) := e (u.val * w₀⁻¹ * N Y) * ξ ψ Y
    have hb : Integrable b (μN μ) := hJe u
    change (∫ Y : W → F, (f (u.val * w₀⁻¹ * N Y) -
        t * e (u.val * w₀⁻¹ * N Y)) * ξ ψ Y ∂μN μ) =
      (∫ Y, a Y ∂μN μ) - t * (∫ Y, b Y ∂μN μ)
    simp only [sub_mul, mul_assoc t]
    change (∫ Y, a Y - t * b Y ∂μN μ) = _
    by_cases ha : Integrable a (μN μ)
    · rw [integral_sub ha (hb.const_mul t), integral_const_mul]
    have hu : u.val ∉ H := by
      intro hu
      have hval (Y : W → F) :
          f (u.val * w₀⁻¹ * N Y) = (χ ⟨u.val, hu⟩ : ℂ) * f (w₀⁻¹ * N Y) := by
        simpa only [mul_one, mul_assoc] using
          hf.1 ⟨u.val, hu⟩ 1 (w₀⁻¹ * N Y) (U).one_mem
      have h1 : Integrable (fun Y : W → F => f (w₀⁻¹ * N Y)) (μN μ) := by
        simpa only [mul_one] using hIf 1
      apply ha
      simp only [a, hval]
      exact (h1.const_mul _).mul_bdd hξ (ae_of_all _ fun _ => (Circle.norm_coe _).le)
    have hd : ¬ Integrable (fun Y => a Y - t * b Y) (μN μ) := by
      intro hd
      have h := hd.add (hb.const_mul t)
      change Integrable (fun Y => (a Y - t * b Y) + t * b Y) (μN μ) at h
      exact ha (by simpa only [sub_add_cancel] using h)
    have hz := hJ₀ u hu
    change (∫ Y, b Y ∂μN μ) = 0 at hz
    rw [integral_undef hd, integral_undef ha, hz, mul_zero, sub_zero]
  have hQ₀ (x : Q) : (Quotient.out x).val ∈ H ↔ x = x₀ := by
    constructor
    · intro hx
      rw [← Quotient.out_eq' x]
      apply rightRel_subgroupOf_mk_eq_mk
      simpa only [Subgroup.coe_one, one_mul] using H.inv_mem hx
    · rintro rfl
      have h := rightRel_subgroupOf_mul_inv_out_mem (P := H) (1 : T)
      simp only [Subgroup.coe_one, one_mul] at h
      exact (inv_mem_iff.mp h)
  have hsum : ∑ x : Q, c (Quotient.out x).1 *
      kpLocalJacquetIntegral D hA v μ ψ e (Quotient.out x).1 = c 1 := by
    rw [Finset.sum_eq_single x₀]
    · let u := Quotient.out x₀
      have hu : u.val ∈ H := (hQ₀ _).mpr rfl
      change c u.val * kpLocalJacquetIntegral D hA v μ ψ e u.val = c 1
      have hcu : c u.val = (χ ⟨u.val, hu⟩ : ℂ)⁻¹ * c 1 := by
        simpa only [mul_one] using hc ⟨u.val, hu⟩ 1 (kpLocalTorusPreimage D v).one_mem
      rw [hJ₁ u hu, hcu]
      have hz : (χ ⟨u.val, hu⟩ : ℂ) ≠ 0 := Units.ne_zero _
      rw [mul_comm _ (c 1), mul_assoc, inv_mul_cancel₀ hz, mul_one]
    · intro x _ hx
      rw [hJ₀ _ (mt (hQ₀ _).mp hx), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hzero := hker d (mem_kpLocalInducedFunctions_sub_smul D hA v hf he t) hl
  change (∑ᶠ x : Q, c (Quotient.out x).1 *
      kpLocalJacquetIntegral D hA v μ ψ d (Quotient.out x).1) = 0 at hzero
  rw [finsum_eq_sum_of_fintype] at hzero
  have hsum' : ∑ x : Q, c (Quotient.out x).1 *
      (t * kpLocalJacquetIntegral D hA v μ ψ e (Quotient.out x).1) = t * c 1 := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [hj, mul_sub, Finset.sum_sub_distrib, hsum', sub_eq_zero] at hzero
  simpa only [finsum_eq_sum_of_fintype] using hzero

section Cofinite

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]

/-- Continuity of the adelic star character makes its normalized local restriction trivial on
the integral torus at almost every tame place. -/
theorem eventually_kpLocalSphericalCharacter_eq_one
    (Hs : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hH : IsKPLocalMaximalAbelianFamily D Hs)
    (hB : kpAdelicLocalProduct D Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ω' : kpAdelicLocalProduct D Hs →* ℂˣ)
    (hω : letI := D.adelicTopology; Continuous ω') :
    ∀ᶠ v in cofinite, v ∈ kpNumberFieldTamePlaces n ∧
      ∀ m : Hs v, (m : (D.localCocycle v).Extension) ∈ D.liftedLevel v →
        kpLocalSphericalCharacter D Hs hB ω' v m = 1 := by
  classical
  let := D.adelicTopology
  let M := kpAdelicLocalProduct D Hs
  let small : Set M := {m | ‖(ω' m : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have hU : small ∈ nhds (1 : M) :=
    (isOpen_lt ((Units.continuous_val.comp hω).sub continuous_const).norm
      continuous_const).mem_nhds (by simp)
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype (M : Set D.cocycle.Extension) (1 : M) small).mp hU
  obtain ⟨S, hS⟩ := D.exists_finset_liftedLevelAway_subset_of_mem_nhds_one hV
  have hS' : ∀ᶠ v in cofinite, v ∉ S :=
    eventually_cofinite.mpr (S.finite_toSet.subset fun _ h => Classical.not_not.mp h)
  filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n, hS'] with v hv hvS
  refine ⟨hv, kpLocalSphericalCharacter_eq_one D Hs hB ω'
    (kpAdelicLocalProduct_le_kpAdelicTorusPreimage D Hs hH.1) v hv ?_⟩
  intro m hm x hx
  have hxS : (x : D.cocycle.Extension) ∈ D.liftedLevelAway S := by
    rw [hx, RestrictedProductCocycleData.mem_liftedLevelAway_iff]
    refine ⟨RestrictedProduct.mulSingle D.liftedLevel v m, fun i => ?_, fun i hi => ?_, rfl⟩
    · by_cases hiv : i = v
      · subst i
        rw [RestrictedProduct.mulSingle_eq_same]
        exact hm.1
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hiv]
        exact (D.liftedLevel i).one_mem
    · have hiv : i ≠ v := by
        rintro rfl
        exact hvS hi
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hiv]
  apply Units.ext
  change (ω' x : ℂ) = 1
  apply complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro j
  have hj : x ^ j ∈ small := hVU (hS ((D.liftedLevelAway S).pow_mem hxS j))
  change ‖(ω' (x ^ j) : ℂ) - 1‖ < (1 / 2 : ℝ) at hj
  simpa only [map_pow, Units.val_pow_eq_pow_val] using hj

end Cofinite

end Langlands.KazhdanPatterson
