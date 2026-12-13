import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Analysis.CompactHeightAverage

/-! # Detection of a Whittaker value by compact averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Covering.CentralCover
open Langlands.CompactRepresentativeWeights Langlands.Analysis.CompactHeightAverage

universe u v

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
  (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
  (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
  (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
  (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (m : Measure B) [IsFiniteMeasure m] [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

include hc hl hlrat hψ hψK

set_option maxHeartbeats 650000 in
/-- If every finite-weight compact average has vanishing Whittaker coefficient at `g`,
then the original coefficient at `g` vanishes. -/
theorem borelWhittakerCoefficient_eq_zero_of_finiteWeights
    {φ : E → ℂ} (hφ : φ ∈ continuousRationalInvariantFunctions s) (g : E)
    (hav : ∀ a ∈ finiteWeights, coverRightCompactKernelAverage B m a φ ∈
      continuousRationalInvariantFunctions s ∧
      borelWhittakerCoefficient U ψ (coverRightCompactKernelAverage B m a φ) g = 0) :
    borelWhittakerCoefficient U ψ φ g = 0 := by
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  let D := patternAdeleDomain K fullUpperPattern fullUpperTransitive (r := r)
  let ν := (patternAdeleMeasure K fullUpperPattern fullUpperTransitive (r := r) μ).restrict D
  have : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    unfold D
    rw [patternAdeleMeasure_domain K _ _ μ hμ]
    exact ENNReal.one_ne_top
  let X := FullUpper (Adeles K) r
  let χ : X → ℂ := fun x => ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
  have hχ : Continuous χ := by
    refine continuous_subtype_val.comp (hψ.comp (continuous_neg.comp ?_))
    exact continuous_simpleRootEntrySum.comp
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  let F : C(X × B, ℂ) := ⟨fun z => φ (l z.1.val * g * z.2) * χ z.1,
    (hφ.1.comp (((hc.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd))).mul (hχ.comp continuous_fst)⟩
  let H := F.curry
  have hI : Integrable H ν := by
    obtain ⟨C, hC, hD⟩ := patternAdeleDomain_subset_compact K fullUpperPattern
      fullUpperTransitive (r := r)
    have hmeas : AEStronglyMeasurable H ν := by
      let := borel (C(B, ℂ))
      have : BorelSpace (C(B, ℂ)) := ⟨rfl⟩
      rw [aestronglyMeasurable_iff_aemeasurable_separable]
      refine ⟨H.continuous.aemeasurable, H '' C, (hC.image H.continuous).isSeparable, ?_⟩
      exact (ae_restrict_iff' (measurableSet_patternAdeleDomain K _ _)).mpr <| Filter.Eventually.of_forall
        fun x hx => Set.mem_image_of_mem _ (hD hx)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn H.continuous.continuousOn
    exact Integrable.of_bound hmeas M
      ((ae_restrict_iff' (measurableSet_patternAdeleDomain K _ _)).mpr <| Filter.Eventually.of_forall
        fun x hx => hM x (hD hx))
  have hz : (∫ x, H x ∂ν) = 0 := by
    apply eq_of_finiteWeights m
    intro a ha
    simp only [ContinuousMap.zero_apply, mul_zero, integral_zero]
    rw [← weightCLM_apply, ← (weightCLM m a).integral_comp_comm hI]
    obtain ⟨hA, hz⟩ := hav a ha
    rw [borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK hA μ hμ] at hz
    refine Eq.trans ?_ hz
    apply integral_congr_ae
    filter_upwards with x
    rw [weightCLM_apply]
    change (∫ b : B, a b * (φ (l x.val * g * b) * χ x) ∂m) =
      (∫ b : B, a b * φ (l x.val * g * b) ∂m) * χ x
    simp_rw [← mul_assoc, integral_mul_const]
  have h1 := DFunLike.congr_fun hz (1 : B)
  rw [ContinuousMap.integral_apply hI, ContinuousMap.zero_apply] at h1
  rw [borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U l hc hl hlrat ψ hψ hψK hφ μ hμ]
  change (∫ x : X, φ (l x.val * g * (1 : E)) * χ x ∂ν) = 0 at h1
  simp only [mul_one] at h1
  exact h1

omit hc hl hlrat hψ hψK in
/-- Averaging a map into continuous functions is linear. -/
def compactAverageMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] E → ℂ) (hT : ∀ y, Continuous (T y)) (a : C(B, ℂ)) : V →ₗ[ℂ] E → ℂ where
  toFun y := coverRightCompactKernelAverage B m a (T y)
  map_add' y z := by
    funext g
    have hi (x : V) : Integrable (fun b : B => a b * T x (g * b)) m :=
      (a.continuous.mul ((hT x).comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [map_add, coverRightCompactKernelAverage, Pi.add_apply, mul_add]
    exact integral_add (hi y) (hi z)
  map_smul' c y := by
    funext g
    simp only [map_smul, coverRightCompactKernelAverage, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ c, integral_const_mul]

/-- A common line for the Whittaker functionals of the compact averages also
contains the Whittaker functional of the original map. -/
theorem borelWhittakerCoefficient_proportional_of_finiteWeights
    {V : Type*} [AddCommGroup V] [Module ℂ V] (L : Module.Dual ℂ V)
    (T : V →ₗ[ℂ] E → ℂ) (hT : ∀ y, T y ∈ continuousRationalInvariantFunctions s) (g : E)
    (hav : ∀ a ∈ finiteWeights,
      (∀ y, coverRightCompactKernelAverage B m a (T y) ∈ continuousRationalInvariantFunctions s) ∧
      ∃ c : ℂ, ∀ y, borelWhittakerCoefficient U ψ (coverRightCompactKernelAverage B m a (T y)) g =
        c * L y) :
    ∃ c : ℂ, ∀ y, borelWhittakerCoefficient U ψ (T y) g = c * L y := by
  have hz (y : V) (hy : L y = 0) : borelWhittakerCoefficient U ψ (T y) g = 0 := by
    apply borelWhittakerCoefficient_eq_zero_of_finiteWeights U l hc hl hlrat ψ hψ hψK B m (hT y)
    intro a ha
    obtain ⟨h, c, he⟩ := hav a ha
    exact ⟨h y, by rw [he, hy, mul_zero]⟩
  by_cases h : ∀ y, L y = 0
  · exact ⟨0, fun y => by rw [hz y (h y), zero_mul]⟩
  push Not at h
  obtain ⟨z, hz'⟩ := h
  let w := (L z)⁻¹ • z
  have hw : L w = 1 := by simp [w, hz']
  refine ⟨borelWhittakerCoefficient U ψ (T w) g, fun y => ?_⟩
  have he := hz (y + (-L y) • w) (by simp [hw])
  rw [map_add, map_smul, borelWhittakerCoefficient_add U l hc hl hlrat ψ hψ hψK (hT y)
    (Submodule.smul_mem _ _ (hT w)), borelWhittakerCoefficient_smul U l hc hl hlrat ψ hψ hψK
    (hT w), Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he.trans (mul_comm _ _)

end Langlands.KazhdanPatterson
