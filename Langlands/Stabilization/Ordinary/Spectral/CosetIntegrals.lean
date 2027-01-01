import Langlands.Stabilization.Ordinary.Spectral.MeasuredSection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Determining a coset integral by invariant continuous weights. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped Pointwise CompactlySupported ComplexConjugate

namespace Langlands.Stabilization.Ordinary.Spectral.MeasuredSection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [MeasurableSpace G] [BorelSpace G] (dh : Measure H)

/-- Integration over a left translate of the subgroup, as a function of the representative. -/
def cosetIntegral (a : C_c(G, ℂ)) (g : G) : ℂ := ∫ h, a (g * h.val) ∂dh

theorem continuous_cosetIntegral [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts dh]
    (hc : IsClosed (H : Set G)) (a : C_c(G, ℂ)) : Continuous (cosetIntegral H dh a) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds g
  let K : Set H := Subtype.val ⁻¹' (U⁻¹ * tsupport a)
  have hK : IsCompact K := hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.inv.mul a.hasCompactSupport)
  have ha : ContinuousOn (fun p : G × H => a (p.1 * p.2.val)) (U ×ˢ Set.univ) :=
    (a.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
  refine (continuousOn_integral_of_compact_support (μ := dh) hK ha ?_).continuousAt hu
  intro p h hp hh
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hh ⟨p⁻¹,by simpa,p * h.val,hs,inv_mul_cancel_left p _⟩

theorem cosetIntegral_mul [dh.IsMulLeftInvariant] (a : C_c(G, ℂ)) (g : G) (h : H) :
    cosetIntegral H dh a (g * h.val) = cosetIntegral H dh a g := by
  simpa only [cosetIntegral, Subgroup.coe_mul, mul_assoc] using
    integral_mul_left_eq_self (μ := dh) (fun k : H => a (g * k.val)) h

variable {H dh} [MeasurableSpace (LeftQuotient H)] {dg : Measure G}
    (W : MeasuredSection H dg dh) [SFinite dh]

attribute [local instance] finite

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
theorem decompose {a : G → ℂ} (ha : Integrable a dg) :
    Integrable (fun x => ∫ h : H, a (W.sectionAt x * h.val) ∂dh) W.base ∧
    (∫ x, ∫ h : H, a (W.sectionAt x * h.val) ∂dh ∂W.base) = ∫ g, a g ∂dg := by
  let p : LeftQuotient H × H → G := fun t => W.sectionAt t.1 * t.2.val
  have hp : MeasurePreserving p (W.base.prod dh) dg := W.preserving
  have hi := hp.integrable_comp_of_integrable ha
  refine ⟨hi.integral_prod_left,(integral_prod (a ∘ p) hi).symm.trans ?_⟩
  have he := ha.aestronglyMeasurable
  rw [← hp.map_eq] at he
  exact (integral_map hp.measurable.aemeasurable he).symm.trans
    (congrArg (fun r => ∫ g, a g ∂r) hp.map_eq)

variable [IsFiniteMeasureOnCompacts dg]

omit [IsTopologicalGroup G] in
theorem weighted (a : C_c(G, ℂ)) (w : C(G, ℂ)) (hw : ∀ g (h : H), w (g * h.val) = w g) :
    Integrable (fun x => w (W.sectionAt x) * cosetIntegral H dh a (W.sectionAt x)) W.base ∧
    (∫ x, w (W.sectionAt x) * cosetIntegral H dh a (W.sectionAt x) ∂W.base) =
      ∫ g, w g * a g ∂dg := by
  have hi : Integrable (fun g => w g * a g) dg :=
    (w.continuous.mul a.continuous).integrable_of_hasCompactSupport a.hasCompactSupport.mul_left
  simpa only [hw, integral_const_mul, cosetIntegral] using W.decompose hi

private theorem zero_of_square {X : Type*} [MeasurableSpace X] {ν : Measure X} {b : X → ℂ}
    (hi : Integrable (fun x => conj (b x) * b x) ν)
    (he : (∫ x, conj (b x) * b x ∂ν) = 0) : b =ᵐ[ν] 0 := by
  have hr := integral_re hi
  rw [he] at hr
  have hn : 0 ≤ fun x => RCLike.re (conj (b x) * b x) := by
    intro x
    simp only [Complex.conj_mul', Complex.ofReal_re, Pi.zero_apply,
      RCLike.re_to_complex, ← Complex.ofReal_pow]
    exact sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi.re).mp (by simpa using hr)] with x hx
  simpa [Complex.conj_mul', ← Complex.ofReal_pow] using hx

include W in
/-- Equality against every continuous invariant weight gives equality at every coset. -/
theorem determine [LocallyCompactSpace G] [dh.IsHaarMeasure] [dg.IsOpenPosMeasure]
    (hc : IsClosed (H : Set G)) (a b : C_c(G, ℂ))
    (he : ∀ w : C(G, ℂ), (∀ g (h : H), w (g * h.val) = w g) →
      (∫ g, w g * a g ∂dg) = ∫ g, w g * b g ∂dg) :
    cosetIntegral H dh a = cosetIntegral H dh b := by
  let r := cosetIntegral H dh a - cosetIntegral H dh b
  have ca := continuous_cosetIntegral H dh hc a
  have cb := continuous_cosetIntegral H dh hc b
  let w : C(G, ℂ) := ⟨fun g => conj (r g), (ca.sub cb).star⟩
  have hw (g) (h : H) : w (g * h.val) = w g := by
    simp only [w,r,ContinuousMap.coe_mk,Pi.sub_apply,cosetIntegral_mul]
  obtain ⟨hia,hea⟩ := W.weighted a w hw
  obtain ⟨hib,heb⟩ := W.weighted b w hw
  have hz : (r ∘ W.sectionAt) =ᵐ[W.base] 0 := by
    apply zero_of_square
    · simp only [Function.comp_apply,r,Pi.sub_apply,mul_sub]
      exact hia.sub hib
    · change (∫ x, w (W.sectionAt x) * (cosetIntegral H dh a (W.sectionAt x) -
        cosetIntegral H dh b (W.sectionAt x)) ∂W.base) = 0
      simp only [mul_sub]
      rw [integral_sub hia hib,hea,heb,he w hw,sub_self]
  apply Measure.eq_of_ae_eq (μ := dg) _ ca cb
  rw [Filter.EventuallyEq, ← W.preserving.map_eq, ae_map_iff W.preserving.measurable.aemeasurable
    (measurableSet_eq_fun ca.measurable cb.measurable)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with p hp
  rw [cosetIntegral_mul,cosetIntegral_mul]
  exact sub_eq_zero.mp hp

end Langlands.Stabilization.Ordinary.Spectral.MeasuredSection

#check Langlands.Stabilization.Ordinary.Spectral.MeasuredSection.cosetIntegral
