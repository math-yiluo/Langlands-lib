import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.HarmonicAnalysis.Distribution.IntegrablePushforward
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Integrable densities from a contracting distribution equation -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set MeasureTheory HarmonicAnalysis Hecke.TestFunction ConicGerm
open scoped _root_.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction to a clopen part, extended by zero. -/
def cut {K : Set X} (hK : IsClopen K) : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat X where
  toFun f := ⟨fun x => LocallyConstant.charFn ℂ hK x * f x,
    (LocallyConstant.charFn ℂ hK).isLocallyConstant.comp₂ f.locallyConstant (· * ·),
    f.hasCompactSupport.mul_left⟩
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm _ _ _

lemma cut_apply {K : Set X} (hK : IsClopen K) (f : SchwartzBruhat X) (x : X) :
    cut hK f x = K.indicator f x := by
  change K.indicator (fun _ => (1 : ℂ)) x * f x = _
  by_cases hx : x ∈ K <;> simp [hx]

lemma cut_sub {K : Set X} (hK : IsClopen K) (f : SchwartzBruhat X) :
    Function.support (cut hK f) ⊆ K := by
  intro x hx
  exact by_contra fun hn => hx (by rw [cut_apply, indicator_of_notMem hn])

lemma cut_eq {K : Set X} (hK : IsClopen K) (f : SchwartzBruhat X)
    (hf : Function.support f ⊆ K) : cut hK f = f := by
  ext x
  rw [cut_apply, indicator_eq_self.2 hf]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} {R S : Distribution X}

/-- Representation on all tests by one integrable density. -/
def HasDensity (μ : Measure X) (R : Distribution X) : Prop :=
  ∃ d : X → ℂ, Integrable d μ ∧ ∀ f : SchwartzBruhat X, R f = ∫ x, d x * f x ∂μ

lemma integrable_test {d : X → ℂ} (hd : Integrable d μ) (f : SchwartzBruhat X) :
    Integrable (fun x => d x * f x) μ := by
  obtain ⟨_, h⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact hd.mul_bdd f.continuous.aestronglyMeasurable (.of_forall h)

lemma HasDensity.add (h : HasDensity μ R) (k : HasDensity μ S) : HasDensity μ (R + S) := by
  obtain ⟨d, hd, hD⟩ := h
  obtain ⟨b, hb, hB⟩ := k
  refine ⟨fun x => d x + b x, hd.add hb, fun f => ?_⟩
  simp only [LinearMap.add_apply, hD, hB, add_mul, integral_add (integrable_test hd f)
    (integrable_test hb f)]

omit [BorelSpace X] in
lemma HasDensity.smul (h : HasDensity μ R) (c : ℂ) : HasDensity μ (c • R) := by
  obtain ⟨d, hd, hD⟩ := h
  refine ⟨fun x => c * d x, hd.const_mul _, fun f => ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, hD, mul_assoc, integral_const_mul]

omit [BorelSpace X] in
lemma HasDensity.push [SigmaFinite ν] (h : HasDensity μ R) (e : X ≃ₜ Y)
    (he : QuasiMeasurePreserving e μ ν) : HasDensity ν (Distribution.pushforward e R) := by
  obtain ⟨d, hd, hD⟩ := h
  obtain ⟨b, hb, hB⟩ := integrablePushforward he.measurable he.absolutelyContinuous d hd
  refine ⟨b, hb, fun f => ?_⟩
  rw [Distribution.pushforward_apply, hD, hB f f.continuous.measurable
    (f.hasCompactSupport.exists_bound_of_continuous f.continuous)]
  rfl

omit [BorelSpace X] in
lemma HasDensity.localize {K : Set X} {hK : IsClopen K} {x : X} (hx : x ∈ K)
    (h : HasDensity μ (R.comp (cut hK))) : DensityAt μ R x := by
  obtain ⟨d, hd, hD⟩ := h
  refine ⟨K, hK.2, hx, d, hd, fun f hf => ?_⟩
  have H := hD f
  rw [LinearMap.comp_apply, cut_eq hK f hf] at H
  simpa only [mul_comm] using H

lemma compact_density [LocallyCompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {K : Set X} (hk : IsCompact K) (hK : IsClopen K) (h : ∀ x ∈ K, DensityAt μ R x) :
    HasDensity μ (R.comp (cut hK)) := by
  let P := fun s : Set X => ∃ U : Set X, IsClopen U ∧ s ⊆ U ∧
    ∀ V : Set X, V ⊆ U → ∀ hV : IsClopen V, HasDensity μ (R.comp (cut hV))
  suffices P K by obtain ⟨_, _, hs, hh⟩ := this; exact hh _ hs _
  refine hk.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅, isClopen_empty, Subset.rfl, fun V hv hV => ?_⟩
    refine ⟨fun _ => 0, integrable_zero _ _ _, fun f => ?_⟩
    have hz : cut hV f = 0 := by
      ext x
      rw [cut_apply, indicator_of_notMem (show x ∉ V from fun hx => hv hx)]
      rfl
    simp [hz]
  · rintro s t hst ⟨U, ho, ht, hh⟩
    exact ⟨U, ho, hst.trans ht, hh⟩
  · rintro s t ⟨U, ho, hs, hU⟩ ⟨B, hb, ht, hB⟩
    refine ⟨U ∪ B, ho.union hb, union_subset_union hs ht, fun V hv hV => ?_⟩
    have h₁ := hU (V ∩ U) inter_subset_right (hV.inter ho)
    have h₂ := hB (V ∩ Uᶜ) (fun x hx => (hv hx.1).resolve_left hx.2) (hV.inter ho.compl)
    convert h₁.add h₂ using 1
    ext f
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_add]
    congr 1
    ext x
    simp only [Submodule.coe_add, Pi.add_apply, cut_apply]
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [hx, hy]
  · intro x hx
    obtain ⟨U, ho, hu, d, hd, hD⟩ := h x hx
    obtain ⟨B, _, hb, hxB, hBU⟩ := exists_compact_clopen (ho.mem_nhds hu)
    refine ⟨B, mem_nhdsWithin_of_mem_nhds (hb.2.mem_nhds hxB), B, hb, Subset.rfl,
      fun V hv hV => ?_⟩
    refine ⟨V.indicator d, hd.indicator hV.2.measurableSet, fun f => ?_⟩
    rw [LinearMap.comp_apply, hD _ ((cut_sub hV f).trans (hv.trans hBU))]
    apply integral_congr_ae
    filter_upwards with y
    rw [cut_apply]
    by_cases hy : y ∈ V <;> simp [hy, mul_comm]

private lemma count_sum {b : ℕ → ℂ} (hb : Integrable b Measure.count) :
    HasSum b (∫ n, b n ∂Measure.count) := by
  rw [integral_countable hb]
  simpa [measureReal_def] using (integrable_count_iff.mp hb).of_norm.hasSum

/-- Sum an inhomogeneous dilation equation on a distribution whose evaluations
along each test orbit eventually stabilize. -/
lemma solve [SigmaFinite μ] (e : X ≃ₜ X) (he : QuasiMeasurePreserving e μ μ)
    (a : ℂ) (ha : ‖a‖ < 1) (hS : HasDensity μ S)
    (hR : ∀ f : SchwartzBruhat X, R f = S f + a * R (pullback e f))
    (hst : ∀ f : SchwartzBruhat X, ∃ z, ∀ᶠ n : ℕ in atTop,
      R ((pullback e)^[n] f) = z) : HasDensity μ R := by
  obtain ⟨d, hd, hD⟩ := hS
  let p := fun u : ℕ × X => e^[u.1] u.2
  have hp : Measurable p := measurable_from_prod_countable_right fun n => he.measurable.iterate n
  have hac : (Measure.count.prod μ).map p ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
    rw [Measure.map_apply hp hs, Measure.prod_apply (hp hs)]
    have hz (n : ℕ) : μ (Prod.mk n ⁻¹' (p ⁻¹' s)) = 0 := (he.iterate n).preimage_null hzero
    simp_rw [hz, lintegral_zero]
  let b := fun u : ℕ × X => a ^ u.1 * d u.2
  have hi : Integrable (fun n : ℕ => a ^ n) Measure.count := by
    rw [integrable_count_iff]
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg a) ha
  have hb : Integrable b (Measure.count.prod μ) := hi.mul_prod hd
  obtain ⟨g, hg, hG⟩ := integrablePushforward hp hac b hb
  refine ⟨g, hg, fun f => ?_⟩
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hi' : Integrable (fun u => b u * f (p u)) (Measure.count.prod μ) :=
    hb.mul_bdd (f.continuous.measurable.comp hp).aestronglyMeasurable
      (.of_forall fun u => hC (p u))
  rw [hG f f.continuous.measurable ⟨C, hC⟩, integral_prod _ hi']
  let F := fun n : ℕ => (pullback e)^[n] f
  have hF (n : ℕ) (x : X) : F n x = f (e^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      change (pullback e)^[n+1] f x = _
      rw [Function.iterate_succ_apply', pullback_apply, Function.iterate_succ_apply]
      exact ih _
  have hsum := (count_sum hi'.integral_prod_left).tendsto_sum_nat
  have heq (n : ℕ) : (∫ x, b (n,x) * f (p (n,x)) ∂μ) = a ^ n * S (F n) := by
    simp only [b, p, hD, hF, mul_assoc, integral_const_mul]
  simp_rw [heq] at hsum ⊢
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, a ^ i * S (F i) = R f - a ^ n * R (F n) := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      have hf : F (n+1) = pullback e (F n) := Function.iterate_succ_apply' _ _ _
      rw [Finset.sum_range_succ, ih, pow_succ, hf, hR (F n)]
      ring
  obtain ⟨z, hz⟩ := hst f
  have ht := tendsto_const_nhds (x := R f) |>.sub
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).mul_const z)
  rw [zero_mul, sub_zero] at ht
  apply tendsto_nhds_unique _ hsum
  apply ht.congr'
  filter_upwards [hz] with n hn
  rw [htel, show R (F n) = z from hn]

section Extension
variable [LocallyCompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- Solve on a compact open neighborhood. The outer annulus supplies one
term and the defect supplies the other. -/
lemma extend [SigmaFinite μ] (e : X ≃ₜ X) (he : QuasiMeasurePreserving e μ μ)
    (b c : ℂ) (ha : ‖b * c‖ < 1) {K : Set X} (hk : IsCompact K) (hK : IsClopen K)
    (hin : e '' K ⊆ K) (hS : ∀ x ∈ K, DensityAt μ S x)
    (hout : ∀ x ∈ K \ e '' K, DensityAt μ R x)
    (hcov : ∀ f : SchwartzBruhat X, Function.support f ⊆ K →
      R (pullback e.symm f) = b * (S f + c * R f))
    (hst : ∀ f : SchwartzBruhat X, ∃ g : X → ℂ, ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ K, f (e^[n] x) = g x) {x : X} (hx : x ∈ K) : DensityAt μ R x := by
  have heK : IsClopen (e '' K) := ⟨e.isClosedMap _ hK.1, e.isOpenMap _ hK.2⟩
  have ho : IsClopen (K \ e '' K) := hK.inter heK.compl
  have h₁ := compact_density (hk.diff heK.2) ho hout
  have h₂ := ((compact_density hk hK hS).push e he).smul b
  refine HasDensity.localize (R := R) (hK := hK) hx (solve e he _ ha (h₁.add h₂) ?_ ?_)
  · intro f
    have hi := hcov _ (cut_sub hK (pullback e f))
    have hf : cut hK f = cut ho f + pullback e.symm (cut hK (pullback e f)) := by
      ext y
      have hy : y ∈ e '' K ↔ e.symm y ∈ K := by
        exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [e.symm_apply_apply], fun hw => ⟨_, hw, e.apply_symm_apply y⟩⟩
      simp only [Submodule.coe_add, Pi.add_apply, pullback_apply, cut_apply]
      by_cases h : y ∈ e '' K
      · simp [h, hin h, hy.mp h]
      · by_cases hk : y ∈ K <;> simp [h, hk, mt hy.mpr h]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Distribution.pushforward_apply]
    rw [hf, map_add, hi]
    ring
  · intro f
    obtain ⟨g, hg⟩ := hst f
    have hF (n : ℕ) (y : X) : (pullback e)^[n] f y = f (e^[n] y) := by
      induction n generalizing y with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', pullback_apply, Function.iterate_succ_apply, ih]
    obtain ⟨m, hm⟩ := hg.exists
    refine ⟨R (cut hK ((pullback e)^[m] f)), ?_⟩
    filter_upwards [hg] with n hn
    rw [LinearMap.comp_apply]
    congr 1
    ext y
    rw [cut_apply, cut_apply]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, indicator_of_mem hy, hF, hF, hn y hy, hm y hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]

lemma zero_of_density (h : ∀ x, DensityAt (0 : Measure X) R x) : R = 0 := by
  ext f
  obtain ⟨d, _, hd⟩ := compact_density (isCompact_support f) (isClopen_support f) (fun x _ => h x)
  have H := hd f
  rw [LinearMap.comp_apply, cut_eq _ f Subset.rfl, integral_zero_measure] at H
  exact H

end Extension
end Langlands.Endoscopy.LieTrace.Cone
