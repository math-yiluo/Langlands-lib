import Langlands.Stabilization.Descent.TamagawaQuotient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Unfolding the integral subgroup along the countable kernel -/

noncomputable section

namespace Langlands.Stabilization.Descent

open MeasureTheory Set

namespace Tamagawa

variable {A T : Type*} [CommGroup A] [CommGroup T]

private theorem kernel_sum (g : A →* T) (K : Subgroup A) (x : A) :
    (∑' γ : g.ker, (K : Set A).indicator (1 : A → ℝ) (γ • x)) =
      (Nat.card {a : K // g a.val = g x} : ℝ) := by
  let s : Set g.ker := {γ | γ.val * x ∈ K}
  let e : s ≃ {a : K // g a.val = g x} :=
    { toFun := fun γ => ⟨⟨γ.val.val * x, γ.property⟩, by
        change g (γ.val.val * x) = _
        rw [map_mul, MonoidHom.mem_ker.mp γ.val.property, one_mul]⟩
      invFun := fun a => ⟨⟨a.val.val / x, by
        simp [MonoidHom.mem_ker, map_div, a.property]⟩, by
          change a.val.val / x * x ∈ K
          rw [div_mul_cancel]; exact a.val.property⟩
      left_inv := fun γ => Subtype.ext (Subtype.ext (mul_div_cancel_right γ.val.val x))
      right_inv := fun a => Subtype.ext (Subtype.ext (div_mul_cancel a.val.val x)) }
  calc
    _ = ∑' γ : g.ker, s.indicator (fun _ => (1 : ℝ)) γ := by
      apply tsum_congr
      intro γ
      by_cases h : γ ∈ s
      · rw [indicator_of_mem h, indicator_of_mem (show γ • x ∈ (K : Set A) from h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show γ • x ∉ (K : Set A) from h)]
    _ = _ := by rw [← tsum_subtype, tsum_const, nsmul_eq_mul, mul_one, Nat.card_congr e]

private theorem count_indicator (g : A →* T) (K : Subgroup A) :
    (fun t => (Nat.card {a : K // g a.val = t} : ℝ)) =
    (K.map g : Set T).indicator (fun _ => (Nat.card (g.comp K.subtype).ker : ℝ)) := by
  funext t
  by_cases h : t ∈ K.map g
  · rw [indicator_of_mem h]
    obtain ⟨x, hx, rfl⟩ := h
    exact congrArg Nat.cast (Nat.card_congr ((g.comp K.subtype).fiberEquivKer ⟨x,hx⟩))
  · rw [indicator_of_notMem h]
    let _ : IsEmpty {a : K // g a.val = t} :=
      ⟨fun a => h ⟨a.val.val, a.val.property, a.property⟩⟩
    simp

variable [MeasurableSpace A] [MeasurableSpace T] [MeasurableMul A]
  (g : A →* T) [Countable g.ker] (μ : Measure A) [μ.IsMulLeftInvariant] {D : Set A}

private theorem domain_push (hg : Measurable g) (hD : IsFundamentalDomain g.ker D μ)
    {D' : Set A} (hD' : IsFundamentalDomain g.ker D' μ) :
    Measure.map g (μ.restrict D') = Measure.map g (μ.restrict D) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply hg hs,
    ← lintegral_indicator_one (hg hs), ← lintegral_indicator_one (hg hs)]
  apply hD'.setLIntegral_eq hD
  intro γ x
  have he : g (γ • x) = g x := by
    change g (γ.val * x) = _
    rw [map_mul, MonoidHom.mem_ker.mp γ.property, one_mul]
  by_cases hx : g x ∈ s
  · have hx' : γ • x ∈ g ⁻¹' s := show g (γ • x) ∈ s from he.symm ▸ hx
    rw [indicator_of_mem hx', indicator_of_mem (show x ∈ g ⁻¹' s from hx)]
    rfl
  · have hx' : γ • x ∉ g ⁻¹' s := fun h => hx (he ▸ (show g (γ • x) ∈ s from h))
    rw [indicator_of_notMem hx', indicator_of_notMem (show x ∉ g ⁻¹' s from hx)]

omit [MeasurableSpace T] in
private theorem domain_count (hD : IsFundamentalDomain g.ker D μ) (K : Subgroup A)
    (hm : MeasurableSet (K : Set A)) (hk : μ (K : Set A) ≠ ⊤) :
    μ.real (K : Set A) = ∫ x in D, (Nat.card {a : K // g a.val = g x} : ℝ) ∂μ := by
  let f := (K : Set A).indicator (1 : A → ℝ)
  have hi : Integrable f μ := (integrable_indicator_iff hm).mpr (integrableOn_const hk)
  rw [← integral_indicator_one hm, hD.integral_eq_tsum'' f hi]
  simp_rw [← kernel_sum]
  symm
  apply integral_tsum
  · exact fun γ => (hi.1.comp_quasiMeasurePreserving
      (measurePreserving_smul γ μ).quasiMeasurePreserving).restrict
  · rw [← hD.lintegral_eq_tsum'' (‖f ·‖ₑ)]
    exact hi.2.ne

end Tamagawa

open Tamagawa

theorem tamagawaQuotient : TamagawaQuotientStatement := by
  intro A T _ _ _ _ _ _ g _ _ μ _ ν _ _ D hg hr hD hmap
  refine ⟨fun _ hD' => (domain_push g μ hg hD hD').trans hmap, ?_, ?_⟩
  · have hd : μ D = ν (g.range : Set T) := by
      have h := congrArg (fun m : Measure T => m univ) hmap
      simpa only [Measure.map_apply hg MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ] using h
    have h := congrArg ENNReal.toReal (MeasureTheory.Subgroup.index_mul_measure g.range hr ν)
    rwa [Measure.real, Measure.real, hd, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  · intro K hm hk him
    let C := fun t => (Nat.card {a : K // g a.val = t} : ℝ)
    have hc : StronglyMeasurable C := by
      unfold C
      rw [count_indicator]
      exact stronglyMeasurable_const.indicator him
    have hi : (g.range : Set T).indicator C = C := by
      funext t
      by_cases ht : t ∈ g.range
      · exact indicator_of_mem ht _
      rw [indicator_of_notMem ht]
      let _ : IsEmpty {a : K // g a.val = t} := ⟨fun a => ht ⟨a.val.val, a.property⟩⟩
      simp [C]
    calc
      _ = ∫ x in D, C (g x) ∂μ := domain_count g μ hD K hm hk
      _ = ∫ t, C t ∂Measure.map g (μ.restrict D) :=
        (integral_map hg.aemeasurable hc.aestronglyMeasurable).symm
      _ = ∫ t, C t ∂ν := by rw [hmap, ← integral_indicator hr, hi]

end Langlands.Stabilization.Descent
