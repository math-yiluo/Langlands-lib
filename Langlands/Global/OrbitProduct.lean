import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Prod

/-! # The orbital measure on a domain for a discrete stabilizer -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [Group K] [MeasurableSpace H] [MeasurableSpace K]
    [MeasurableSpace X] (j : K →* H) (μ : Measure H) (κ : Measure K) (ξ : Measure X) (p : H → X)

/-- Product integration in orbit coordinates. The section only needs the orbit
identity almost everywhere for the base measure. -/
def IsOrbitProduct : Prop :=
  Measurable p ∧ ∃ c : X → H, Measurable c ∧
    (∀ᵐ x ∂ξ, ∀ k, p (j k * c x) = x) ∧
    (κ.prod ξ).map (fun z => j z.1 * c z.2) = μ

variable [MeasurableMul₂ H] (hj : Measurable j) (hinj : Function.Injective j)
    (Γ : Subgroup K) (s : Set H) (hs : MeasurableSet s)
    (ht : ∀ y, ∃! g : Γ.map j, (g : H) * y ∈ s)

include hj hinj hs ht in
/-- Slicing a strict domain along any translate of the stabilizer gives a
domain in the stabilizer. -/
theorem isFundamentalDomain_mul_preimage (y : H) :
    IsFundamentalDomain Γ ((fun k => j k * y) ⁻¹' s) κ := by
  refine IsFundamentalDomain.mk' (hs.preimage (hj.mul measurable_const)).nullMeasurableSet ?_
  intro k
  obtain ⟨⟨g,⟨l,hl,rfl⟩⟩,hg,hg'⟩ := ht (j k * y)
  refine ⟨⟨l,hl⟩, ?_, ?_⟩
  · change j (l * k) * y ∈ s
    rw [map_mul, mul_assoc]
    exact hg
  · intro l' hl'
    change j ((l' : K) * k) * y ∈ s at hl'
    rw [map_mul, mul_assoc] at hl'
    exact Subtype.ext (hinj (congrArg Subtype.val (hg' ⟨j l', l', l'.property, rfl⟩ hl')))

variable [MeasurableMul K] [κ.IsMulLeftInvariant] [Countable Γ] [SFinite κ] [SFinite ξ]

include hj hinj hs ht in
/-- On a rational stabilizer domain the pushforward is the orbit measure
multiplied by the covolume of the rational subgroup in the stabilizer. -/
theorem IsOrbitProduct.map_restrict (h : IsOrbitProduct j μ κ ξ p)
    {D : Set K} (hD : IsFundamentalDomain Γ D κ) : (μ.restrict s).map p = κ D • ξ := by
  obtain ⟨hp,c,hc,hpc,rfl⟩ := h
  have hm : Measurable (fun z : K × X => j z.1 * c z.2) :=
    (hj.comp measurable_fst).mul (hc.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hp hA, Measure.restrict_apply (hp hA), Measure.map_apply hm ((hp hA).inter hs),
    Measure.prod_apply_symm (hm ((hp hA).inter hs)), Measure.smul_apply, smul_eq_mul,
    ← setLIntegral_const, ← lintegral_indicator hA]
  apply lintegral_congr_ae
  filter_upwards [hpc] with x hx
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    have he := (isFundamentalDomain_mul_preimage j κ hj hinj Γ s hs ht (c x)).measure_eq hD
    refine Eq.trans (congrArg κ ?_) he
    ext k
    change (p (j k * c x) ∈ A ∧ j k * c x ∈ s) ↔ j k * c x ∈ s
    simp [hx, h]
  · rw [indicator_of_notMem h, ← measure_empty (μ := κ)]
    apply congrArg κ
    ext k
    change (p (j k * c x) ∈ A ∧ j k * c x ∈ s) ↔ k ∈ (∅ : Set K)
    simp [hx, h]

end Langlands.Global.WeilSiegel
