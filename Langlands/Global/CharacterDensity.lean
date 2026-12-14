import Langlands.Global.RankinSelberg.EqualAnalyticFourierSeries

/-! # Continuous densities from summable character moments -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.EqualAnalytic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

section Push

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (q : Y → X) (hq : Measurable q)
    (f : Y → ℂ) (hf : Integrable f μ)

include hq hf in
omit [T2Space X] in
private theorem integrable_weighted_comp (g : C(X, ℂ)) : Integrable (fun y => f y * g (q y)) μ :=
  hf.mul_bdd (c := ‖g‖) (g.continuous.measurable.comp hq).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => g.norm_coe_le_norm (q y))

/-- Integration against the image of the density `f` by a measurable map to
a compact space, as a bounded functional on continuous tests. -/
def weightedImageFunctional : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ y, f y * g (q y) ∂μ
      map_add' := fun g h => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_weighted_comp μ q hq f hf g)
          (integrable_weighted_comp μ q hq f hf h)
      map_smul' := fun a g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (f _) a]
        exact integral_const_mul a _ }
    (∫ y, ‖f y‖ ∂μ) (fun g => by
      change ‖∫ y, f y * g (q y) ∂μ‖ ≤ _
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (integrable_weighted_comp μ q hq f hf g).norm (hf.norm.mul_const _) fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _))

end Push

variable {I : Type*} [AddGroup I] (e : I → C(X, ℂ)) (he : IsCharacterFamily e)
    (L : C(X, ℂ) →L[ℂ] ℂ)

/-- The Fourier series with coefficients given by the moments of a functional. -/
def characterDensity : C(X, ℂ) := ∑' i, L (star (e i)) • e i

include he in
omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
private theorem character_term_bound (i : I) : ‖L (star (e i)) • e i‖ ≤ ‖L (star (e i))‖ := by
  rw [norm_smul]
  have h : ‖e i‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (he.norm_apply i x).le
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (mul_one _).le

include he in
omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem summable_characterDensity (hs : Summable fun i => ‖L (star (e i))‖) :
    Summable fun i => L (star (e i)) • e i :=
  Summable.of_norm_bounded hs (character_term_bound e he L)

include he in
omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem norm_characterDensity_le (hs : Summable fun i => ‖L (star (e i))‖) :
    ‖characterDensity e L‖ ≤ ∑' i, ‖L (star (e i))‖ := by
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (character_term_bound e he L) hs
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (character_term_bound e he L) hs)

variable (ν : Measure X) [IsProbabilityMeasure ν]
    (horth : ∀ i, i ≠ 0 → ∫ x, e i x ∂ν = 0)

include he horth in
omit [T2Space X] in
private theorem pairing_characterDensity (hs : Summable fun i => ‖L (star (e i))‖) (j : I) :
    pairingCLM ν (star (e j)) (characterDensity e L) = L (star (e j)) := by
  rw [characterDensity, ContinuousLinearMap.map_tsum _ (summable_characterDensity e he L hs)]
  have h (i : I) : pairingCLM ν (star (e j)) (L (star (e i)) • e i) =
      if i = j then L (star (e i)) else 0 := by
    rw [map_smul, pairingCLM_apply]
    simp only [ContinuousMap.star_apply, integral_mul_star ν he horth]
    split_ifs <;> simp
  simp_rw [h]
  exact tsum_ite_eq j _

include he horth in
/-- A summable family of character moments gives a continuous density of
the functional with respect to the reference probability measure. -/
theorem integral_characterDensity (hsep : ∀ x y : X, x ≠ y → ∃ i, e i x ≠ e i y)
    (hs : Summable fun i => ‖L (star (e i))‖) (g : C(X, ℂ)) :
    (∫ x, characterDensity e L x * g x ∂ν) = L g := by
  let M := pairingCLM ν (characterDensity e L) - L
  have hker : (Submodule.span ℂ (Set.range e) : Set C(X, ℂ)) ⊆
      (LinearMap.ker (M : C(X, ℂ) →ₗ[ℂ] ℂ) : Set C(X, ℂ)) := by
    apply SetLike.coe_subset_coe.mpr
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change pairingCLM ν (characterDensity e L) (e i) - L (e i) = 0
    rw [sub_eq_zero, pairingCLM_apply]
    have h := pairing_characterDensity e he L ν horth hs (-i)
    rw [he.neg, star_star, pairingCLM_apply] at h
    simpa only [mul_comm] using h
  have hg : g ∈ (characterAlgebra he).topologicalClosure := by
    rw [characterAlgebra_topologicalClosure he hsep]
    trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe, characterAlgebra_coe] at hg
  have hz : M g = 0 := (closure_minimal hker M.isClosed_ker) hg
  change pairingCLM ν (characterDensity e L) g - L g = 0 at hz
  rw [sub_eq_zero, pairingCLM_apply] at hz
  simpa only [mul_comm] using hz

end Langlands.Global.WeilSiegel
