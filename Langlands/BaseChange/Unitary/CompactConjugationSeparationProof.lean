import Langlands.BaseChange.Unitary.CompactConjugationSeparation

/-! # Class functions determine conjugation averages -/

noncomputable section

open MeasureTheory Set Function
open scoped CompactlySupported

namespace Langlands.BaseChange.Unitary

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Measure K) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
  (j : K →* G) (hj : Continuous j)

omit [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup K] [T2Space K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] in
include hj in
private theorem conjugate_support_bound (f : C_c(G, ℂ)) :
    ∃ s : Set G, IsCompact s ∧ ∀ x : G, ∀ k : K, f ((j k)⁻¹ * x * j k) ≠ 0 → x ∈ s := by
  let r : K × G → G := fun p => j p.1 * p.2 * (j p.1)⁻¹
  have hr : Continuous r := by unfold r; fun_prop
  refine ⟨_, (isCompact_univ.prod f.hasCompactSupport).image hr, fun x k h => ?_⟩
  exact ⟨(k, (j k)⁻¹ * x * j k), ⟨trivial, subset_tsupport _ h⟩, by simp [r, mul_assoc]⟩

private def conjAverage (hj : Continuous j) (f : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ k, f ((j k)⁻¹ * x * j k) ∂ρ
  continuous_toFun := by
    have h : Continuous (uncurry fun (x : G) (k : K) => f ((j k)⁻¹ * x * j k)) := by
      change Continuous (fun p : G × K => f ((j p.2)⁻¹ * p.1 * j p.2))
      fun_prop
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ρ) h isCompact_univ
  hasCompactSupport' := by
    obtain ⟨s, hs, hb⟩ := conjugate_support_bound j hj f
    refine HasCompactSupport.of_support_subset_isCompact hs fun x hx => ?_
    by_contra hn
    have hz (k : K) : f ((j k)⁻¹ * x * j k) = 0 :=
      Classical.byContradiction fun h => hn (hb x k h)
    apply hx
    simp [hz]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [T2Space K] [SecondCountableTopology K] in
private theorem conjAverage_invariant
    (horb : ∀ x y : G, ∃ k : K, y⁻¹ * x * y = (j k)⁻¹ * x * j k)
    (f : C_c(G, ℂ)) (x y : G) :
    conjAverage ρ j hj f (y⁻¹ * x * y) = conjAverage ρ j hj f x := by
  obtain ⟨a, ha⟩ := horb x y
  rw [ha]
  change (∫ k, f ((j k)⁻¹ * ((j a)⁻¹ * x * j a) * j k) ∂ρ) =
    ∫ k, f ((j k)⁻¹ * x * j k) ∂ρ
  simpa only [map_mul, mul_inv_rev, mul_assoc] using
    integral_mul_left_eq_self (μ := ρ) (fun k => f ((j k)⁻¹ * x * j k)) a

omit [T2Space G] [T2Space K] [ρ.IsMulLeftInvariant] in
private theorem integral_conjAverage (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    [SigmaFinite ν] (hν : ∀ k : K, MeasurePreserving (fun x => (j k)⁻¹ * x * j k) ν ν)
    (f : C_c(G, ℂ)) : (∫ x, conjAverage ρ j hj f x ∂ν) = ∫ x, f x ∂ν := by
  let F : G × K → ℂ := fun p => f ((j p.2)⁻¹ * p.1 * j p.2)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨s, hs, hb⟩ := conjugate_support_bound j hj f
  have hsF : HasCompactSupport F := by
    refine .of_support_subset_isCompact (hs.prod isCompact_univ) fun p hp => ?_
    exact ⟨hb p.1 p.2 hp, trivial⟩
  have hi := hc.integrable_of_hasCompactSupport (μ := ν.prod ρ) hsF
  have hk (k : K) : (∫ x, F (x, k) ∂ν) = ∫ x, f x ∂ν := by
    change (∫ x, f ((j k)⁻¹ * x * j k) ∂ν) = _
    rw [← integral_map (μ := ν) (f := fun x => f x) (hν k).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
      (hν k).map_eq]
  calc
    _ = ∫ k, ∫ x, F (x, k) ∂ν ∂ρ :=
      (integral_prod F hi).symm.trans (integral_prod_symm F hi)
    _ = _ := by simp [hk]

omit [T2Space G] [T2Space K] [ρ.IsMulLeftInvariant] in
private theorem conj_pairing_zero (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (f q : C_c(G, ℂ)) (hq : ∀ x y : G, q (y⁻¹ * x * y) = q x)
    (hf : (∫ x, f x * q x ∂μ) = 0) : (∫ x, conjAverage ρ j hj f x * q x ∂μ) = 0 := by
  have hm (k : K) : MeasurePreserving (fun x => (j k)⁻¹ * x * j k) μ μ :=
    (measurePreserving_mul_right μ (j k)).comp (measurePreserving_mul_left μ (j k)⁻¹)
  have he (x : G) : conjAverage ρ j hj (f * q) x = conjAverage ρ j hj f x * q x := by
    change (∫ k, f ((j k)⁻¹ * x * j k) * q ((j k)⁻¹ * x * j k) ∂ρ) =
      (∫ k, f ((j k)⁻¹ * x * j k) ∂ρ) * q x
    simp only [hq, integral_mul_const]
  simp_rw [← he]
  rw [integral_conjAverage ρ j hj μ hm]
  exact hf

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] in
private theorem eq_zero_of_conj_pairing (μ : Measure G) [μ.IsHaarMeasure]
    (a : C_c(G, ℂ)) (h : (∫ x, a x * star a x ∂μ) = 0) (x : G) : a x = 0 := by
  have he : (∫ x, a x * star a x ∂μ) = ((∫ x, ‖a x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext y
    rw [mul_comm]
    change (starRingEnd ℂ) (a y) * a y = _
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [he] at h
  have hz : (∫ x, ‖a x‖ ^ 2 ∂μ) = 0 := by exact_mod_cast h
  have hc : Continuous fun x => ‖a x‖ ^ 2 := a.continuous.norm.pow 2
  have hs : HasCompactSupport fun x => ‖a x‖ ^ 2 :=
    a.hasCompactSupport.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖a x‖)
    (hc.integrable_of_hasCompactSupport hs)).mp hz
  have hp : ‖a x‖ ^ 2 = 0 := congrFun ((hc.ae_eq_iff_eq μ continuous_const).mp hae) x
  simpa using hp

/-- The averaged difference is orthogonal to its own complex conjugate under
bilinear integration, so the two compact averages agree everywhere. -/
theorem compactConjugationSeparation : CompactConjugationSeparation := by
  intro G K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ ρ _ _ j hj horb f g hfg
  let q := star (conjAverage ρ j hj (f - g))
  have hq (x y : G) : q (y⁻¹ * x * y) = q x := by
    simp only [q, CompactlySupportedContinuousMap.star_apply,
      conjAverage_invariant ρ j hj horb]
  have hi (a : C_c(G, ℂ)) : Integrable (fun x => a x * q x) μ :=
    (a * q).continuous.integrable_of_hasCompactSupport (a * q).hasCompactSupport
  have hz : (∫ x, (f - g) x * q x ∂μ) = 0 := by
    simp only [CompactlySupportedContinuousMap.sub_apply, sub_mul]
    rw [integral_sub (hi f) (hi g), hfg q hq, sub_self]
  have he := eq_zero_of_conj_pairing μ (conjAverage ρ j hj (f - g))
    (conj_pairing_zero ρ j hj μ (f - g) q hq hz)
  have hav (x : G) : conjAverage ρ j hj f x = conjAverage ρ j hj g x := by
    have hi' (a : C_c(G, ℂ)) : Integrable (fun k => a ((j k)⁻¹ * x * j k)) ρ := by
      have hc : Continuous (fun k => a ((j k)⁻¹ * x * j k)) := by fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hx := he x
    change (∫ k, f ((j k)⁻¹ * x * j k) - g ((j k)⁻¹ * x * j k) ∂ρ) = 0 at hx
    rw [integral_sub (hi' f) (hi' g)] at hx
    exact sub_eq_zero.mp hx
  refine ⟨hav, ?_⟩
  intro ν _ _ hν
  rw [← integral_conjAverage ρ j hj ν hν f, ← integral_conjAverage ρ j hj ν hν g]
  exact integral_congr_ae (ae_of_all _ hav)

end Langlands.BaseChange.Unitary
