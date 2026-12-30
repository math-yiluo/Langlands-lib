import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Testing the normalization of integration along group fibers -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {C G K : Type*} [Group C] [Group G] [Group K]
  [MeasurableSpace C] [MeasurableSpace G] [MeasurableSpace K]
  {i : K →* C} {p : C →* G} {dk : Measure K}
  {f g : C → ℝ≥0∞} {A B : G → ℝ≥0∞}

/-- The measurable fiber average, with zero values outside the image. -/
structure FiberAverage (i : K →* C) (p : C →* G) (dk : Measure K)
    (f : C → ℝ≥0∞) (A : G → ℝ≥0∞) : Prop where
  source : Measurable f
  target : Measurable A
  off : ∀ y, y ∉ Set.range p → A y = 0
  onMap : ∀ x, A (p x) = ∫⁻ k, f (i k * x) ∂dk

namespace FiberAverage

variable [MeasurableMul₂ C] [MeasurableMul₂ G]
  [MeasurableInv K] [MeasurableInv G]
  (dc : Measure C) [SFinite dc] [dc.IsMulLeftInvariant] [dc.IsMulRightInvariant]
  (dg : Measure G) [SFinite dg] [dg.IsMulLeftInvariant] [dg.IsInvInvariant]
  [SFinite dk] [dk.IsInvInvariant]

omit [MeasurableSpace K] [MeasurableInv K] [SFinite dc] in
private theorem swap_translate (i : K →* C) (f g : C → ℝ≥0∞) (z : C) (k : K) :
    (∫⁻ x, f x * g (i k * (x * z)) ∂dc) =
      ∫⁻ x, g x * f (i k⁻¹ * (x * z⁻¹)) ∂dc := by
  let r := fun x : C => g x * f (i k⁻¹ * (x * z⁻¹))
  calc
    _ = ∫⁻ x, r (i k * (x * z)) ∂dc := by
      refine lintegral_congr fun x => ?_
      simp only [r, map_inv, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
      exact mul_comm _ _
    _ = ∫⁻ x, r (i k * x) ∂dc := lintegral_mul_right_eq_self (fun x => r (i k * x)) z
    _ = _ := lintegral_mul_left_eq_self r (i k)

omit [MeasurableMul₂ G] [MeasurableInv K] [MeasurableInv G] [dc.IsMulLeftInvariant]
  [dc.IsMulRightInvariant] [dk.IsInvInvariant] in
private theorem expand (hi : Measurable i) (hf : Measurable f)
    (hB : FiberAverage i p dk g B) (z : C) :
    (∫⁻ x, f x * B (p x * p z) ∂dc) =
      ∫⁻ k, ∫⁻ x, f x * g (i k * (x * z)) ∂dc ∂dk := by
  have hm : Measurable (fun t : C × K => f t.1 * g (i t.2 * (t.1 * z))) :=
    (hf.comp measurable_fst).mul (hB.source.comp
      ((hi.comp measurable_snd).mul (measurable_fst.mul_const z)))
  calc
    _ = ∫⁻ x, ∫⁻ k, f x * g (i k * (x * z)) ∂dk ∂dc := by
      refine lintegral_congr fun x => ?_
      rw [← map_mul, hB.onMap]
      exact (lintegral_const_mul _ (hB.source.comp (hi.mul_const (x * z)))).symm
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

omit [MeasurableMul₂ G] [MeasurableInv G] in
private theorem exchange (hi : Measurable i)
    (hA : FiberAverage i p dk f A) (hB : FiberAverage i p dk g B) (y : G) :
    (∫⁻ x, f x * B (p x * y) ∂dc) = ∫⁻ x, g x * A (p x * y⁻¹) ∂dc := by
  by_cases hy : y ∈ Set.range p
  · obtain ⟨z, rfl⟩ := hy
    rw [← map_inv, expand dc hi hA.source hB, expand dc hi hB.source hA]
    simp_rw [swap_translate dc i f g z]
    exact lintegral_inv_eq_self
      (fun k => ∫⁻ x, g x * f (i k * (x * z⁻¹)) ∂dc)
  · have h₁ (x : C) : B (p x * y) = 0 := by
      apply hB.off
      rintro ⟨w, hw⟩
      exact hy ⟨x⁻¹ * w, by rw [map_mul, map_inv, hw, inv_mul_cancel_left]⟩
    have h₂ (x : C) : A (p x * y⁻¹) = 0 := by
      apply hA.off
      rintro ⟨w, hw⟩
      exact hy ⟨(x⁻¹ * w)⁻¹, by rw [map_inv, map_mul, map_inv, hw, inv_mul_cancel_left, inv_inv]⟩
    simp only [h₁, h₂, mul_zero]

omit [MeasurableMul₂ C] [MeasurableInv G] [dc.IsMulLeftInvariant] [dc.IsMulRightInvariant]
  [dg.IsInvInvariant] in
private theorem product (hp : Measurable p) (hf : Measurable f) (hB : Measurable B) :
    (∫⁻ x, f x ∂dc) * (∫⁻ y, B y ∂dg) =
      ∫⁻ y, ∫⁻ x, f x * B (p x * y) ∂dc ∂dg := by
  have hm : Measurable (fun t : C × G => f t.1 * B (p t.1 * t.2)) :=
    (hf.comp measurable_fst).mul (hB.comp ((hp.comp measurable_fst).mul measurable_snd))
  calc
    _ = ∫⁻ x, ∫⁻ y, f x * B (p x * y) ∂dg ∂dc := by
      rw [← lintegral_mul_const _ hf]
      refine lintegral_congr fun x => ?_
      have hv : Measurable (fun y => B (p x * y)) :=
        hB.comp (measurable_const.mul measurable_id)
      rw [lintegral_const_mul _ hv,
        lintegral_mul_left_eq_self B (p x)]
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- The two integrals are proportional across all pairs of averaged functions.
No finiteness or surjectivity is needed for the cross multiplication. -/
theorem cross (hi : Measurable i) (hp : Measurable p)
    (hA : FiberAverage i p dk f A) (hB : FiberAverage i p dk g B) :
    (∫⁻ x, f x ∂dc) * (∫⁻ y, B y ∂dg) = (∫⁻ x, g x ∂dc) * (∫⁻ y, A y ∂dg) := by
  rw [product dc dg hp hA.source hB.target, product dc dg hp hB.source hA.target]
  simp_rw [exchange dc hi hA hB]
  exact lintegral_inv_eq_self (fun y => ∫⁻ x, g x * A (p x * y) ∂dc)

private theorem eq_of_ratio {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ι → ℝ≥0∞}
    {u v : ℝ≥0∞} (h : ∀ᶠ j in l, u * b j = a j * v)
    (ht : Tendsto (fun j => (b j).toReal / (a j).toReal) l (𝓝 1)) : u = v := by
  have hs := ENNReal.Tendsto.const_mul (a := u) (ENNReal.tendsto_ofReal ht)
    (Or.inl (by simp))
  rw [ENNReal.ofReal_one, mul_one] at hs
  refine tendsto_nhds_unique_of_eventuallyEq hs tendsto_const_nhds ?_
  filter_upwards [h, ht.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by exact zero_lt_one))] with j hj htj
  have h₀ : (a j).toReal ≠ 0 := by
    intro he
    simp [he] at htj
  have h₁ : (b j).toReal ≠ 0 := by
    intro he
    simp [he] at htj
  obtain ⟨ha, ha'⟩ := ENNReal.toReal_ne_zero.mp h₀
  obtain ⟨_, hb'⟩ := ENNReal.toReal_ne_zero.mp h₁
  change u * ENNReal.ofReal ((b j).toReal / (a j).toReal) = v
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos ha ha'), ENNReal.ofReal_toReal hb',
    ENNReal.ofReal_toReal ha']
  apply (ENNReal.mul_left_inj ha ha').mp
  rw [mul_assoc, ENNReal.div_mul_cancel ha ha', hj, mul_comm]

/-- An asymptotic normalization on any one family implies the exact integral
formula for every measurable pair, including infinite integrals. -/
theorem integral_eq_of_tendsto (hi : Measurable i) (hp : Measurable p)
    (hA : FiberAverage i p dk f A) {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → C → ℝ≥0∞} {B : ι → G → ℝ≥0∞}
    (hB : ∀ᶠ j in l, FiberAverage i p dk (g j) (B j))
    (ht : Tendsto (fun j => (∫⁻ y, B j y ∂dg).toReal / (∫⁻ x, g j x ∂dc).toReal) l (𝓝 1)) :
    (∫⁻ y, A y ∂dg) = ∫⁻ x, f x ∂dc :=
  (eq_of_ratio (a := fun j => ∫⁻ x, g j x ∂dc) (b := fun j => ∫⁻ y, B j y ∂dg)
    (hB.mono fun _ h => cross dc dg hi hp hA h) ht).symm

end FiberAverage

end Langlands.QuotientIntegration
