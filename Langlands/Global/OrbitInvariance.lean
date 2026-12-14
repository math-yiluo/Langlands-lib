import Langlands.Global.OrbitProduct
import Mathlib.MeasureTheory.Group.Prod

/-! # Product integration from invariance of the orbit measure -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableInv H] (μ : Measure H) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

private theorem orbital_cross (ρ : Measure H) [SFinite ρ] [ρ.IsMulRightInvariant]
    {s A : Set H} (hs : MeasurableSet s) (hA : MeasurableSet A) :
    ρ s * μ A⁻¹ = ρ A * μ s := by
  rw [← prod_prod, ← prod_prod,
    ← (measurePreserving_mul_prod_inv_right ρ μ).measure_preimage (hs.prod hA.inv).nullMeasurableSet,
    ← (measurePreserving_prod_mul ρ μ).measure_preimage (hA.prod hs).nullMeasurableSet]
  apply congrArg (ρ.prod μ)
  ext z
  simp [and_comm]

/-- A right invariant s-finite measure agrees with a bi-invariant s-finite
measure if they agree on one measurable set of finite positive mass. -/
theorem eq_biinvariant_of_rightInvariant (ρ : Measure H) [SFinite ρ] [ρ.IsMulRightInvariant]
    {s : Set H} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞) (he : ρ s = μ s) : ρ = μ := by
  ext A hA
  apply (ENNReal.mul_left_inj h0 hf).mp
  rw [← orbital_cross μ ρ hs hA, ← orbital_cross μ μ hs hA, he]

variable [Group K] [MeasurableSpace K] [MeasurableMul K] [MeasurableSpace X]
    (j : K →* H) (κ : Measure K) (ξ : Measure X) (p : H → X) (c : X → H)

/-- A measurable section on almost every orbit point, with the stabilizer
coset identity and the right translations preserving the base measure. -/
def IsInvariantOrbitSection : Prop :=
  Measurable p ∧ Measurable c ∧ (∀ᵐ x ∂ξ, p (c x) = x) ∧
  (∀ k y, p (j k * y) = p y) ∧ (∀ y z, p y = p z → ∃ k, y = j k * z) ∧
  ∀ g, ∃ T : X → X, MeasurePreserving T ξ ξ ∧ ∀ y, p (y * g) = T (p y)

variable [SFinite κ] [SFinite ξ] [κ.IsMulRightInvariant] (hj : Measurable j)

omit [MeasurableInv H] in
include hj in
/-- Integrating along the translates of the stabilizer gives a right invariant
measure. The change of stabilizer coordinate need only exist pointwise. -/
theorem IsInvariantOrbitSection.rightInvariant (h : IsInvariantOrbitSection j ξ p c) :
    IsMulRightInvariant ((κ.prod ξ).map (fun z => j z.1 * c z.2)) := by
  obtain ⟨_, hc, hp, _, hf, ht⟩ := h
  let F : K × X → H := fun z => j z.1 * c z.2
  have hm : Measurable F := (hj.comp measurable_fst).mul (hc.comp measurable_snd)
  apply (forall_measure_preimage_mul_right_iff _).mp
  intro g A hA
  obtain ⟨T, hT, he⟩ := ht g
  let f : X → ℝ≥0∞ := fun x => κ ((fun k => F (k,x)) ⁻¹' A)
  have hfm : Measurable f := measurable_measure_prodMk_right (hm hA)
  rw [map_apply hm (measurable_mul_const g hA), map_apply hm hA,
    prod_apply_symm (hm (measurable_mul_const g hA)), prod_apply_symm (hm hA)]
  refine Eq.trans ?_ (hT.lintegral_comp hfm)
  apply lintegral_congr_ae
  filter_upwards [hp, hT.quasiMeasurePreserving.ae hp] with x hx hx'
  obtain ⟨l, hl⟩ := hf (c x * g) (c (T x)) (by rw [he, hx, hx'])
  change _ = κ ((fun k => F (k,T x)) ⁻¹' A)
  conv_rhs => rw [← measure_preimage_mul_right κ l]
  apply congrArg κ
  ext k
  change (j k * c x * g ∈ A) ↔ (j (k * l) * c (T x) ∈ A)
  rw [mul_assoc, hl, map_mul, mul_assoc]

include hj in
/-- It suffices to normalize the section formula on one finite positive set. -/
theorem IsInvariantOrbitSection.orbitProduct (h : IsInvariantOrbitSection j ξ p c)
    {s : Set H} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞)
    (he : (κ.prod ξ) ((fun z => j z.1 * c z.2) ⁻¹' s) = μ s) :
    IsOrbitProduct j μ κ ξ p := by
  have := h.rightInvariant j κ ξ p c hj
  refine ⟨h.1, c, h.2.1, ?_, eq_biinvariant_of_rightInvariant μ _ hs h0 hf ?_⟩
  · filter_upwards [h.2.2.1] with x hx
    intro k
    rw [h.2.2.2.1, hx]
  · have hm : Measurable (fun z : K × X => j z.1 * c z.2) :=
      (hj.comp measurable_fst).mul (h.2.1.comp measurable_snd)
    rw [map_apply hm hs, he]

end Langlands.Global.WeilSiegel
