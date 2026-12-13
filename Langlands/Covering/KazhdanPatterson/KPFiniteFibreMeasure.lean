import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Invariant measures by finite fibre summation -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open scoped ENNReal

/-- A finite family over each point, well-defined up to translation of its indices,
transfers a finite measure while preserving equivariance. -/
def KPFiniteFibreMeasureStatement : Prop :=
  ∀ {X Y Z A : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [MeasurableSpace Z]
    [Group A] [Finite A] (p : X → Y) (q : A → X → Z),
    Measurable p → Function.Surjective p → (∀ a, Measurable (q a)) →
    (∀ x y, p x = p y → ∃ b, ∀ a, q a x = q (a * b) y) →
    ∀ (μ : Measure Y) [IsFiniteMeasure μ], μ ≠ 0 →
    ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ν ≠ 0 ∧
      ∀ (T : X → X) (R : Y → Y) (S : Z → Z),
        (∀ x, p (T x) = R (p x)) → (∀ a x, q a (T x) = S (q a x)) →
        MeasurePreserving R μ μ → Measurable S → MeasurePreserving S ν ν

theorem kpFiniteFibreMeasure : KPFiniteFibreMeasureStatement := by
  classical
  intro X Y Z A _ _ _ _ _ _ _ p q hp hsur hq horbit μ _ hμ
  let := Fintype.ofFinite A
  let κ : Y → Measure Z := fun y =>
    Measure.sum fun a => Measure.dirac (q a (Function.surjInv hsur y))
  have eval (x : X) (B : Set Z) : κ (p x) B = ∑ a, Measure.dirac (q a x) B := by
    obtain ⟨b, hb⟩ := horbit _ x (Function.surjInv_eq hsur (p x))
    unfold κ
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    simp_rw [hb]
    exact Equiv.sum_comp (Equiv.mulRight b) (fun a => Measure.dirac (q a x) B)
  have hm : Measurable κ := by
    apply (hp.measurable_comp_iff_of_surjective hsur).mp
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [Function.comp_apply, eval]
    exact Finset.measurable_sum _ fun a _ =>
      (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (hq a))
  have mass : (μ.bind κ) Set.univ = (Fintype.card A : ℝ≥0∞) * μ Set.univ := by
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    simp [κ, lintegral_const]
  refine ⟨μ.bind κ, ⟨?_⟩, ?_, ?_⟩
  · rw [mass]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)
  · rw [Ne, ← Measure.measure_univ_eq_zero, mass]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
      (Measure.measure_univ_eq_zero.not.mpr hμ)
  intro T R S hpT hqT hR hS
  refine ⟨hS, ?_⟩
  ext B hB
  rw [Measure.map_apply hS hB, Measure.bind_apply (hS hB) hm.aemeasurable,
    Measure.bind_apply hB hm.aemeasurable, ← hR.lintegral_comp (f := fun y => κ y B) ((Measure.measurable_coe hB).comp hm)]
  apply lintegral_congr
  intro y
  obtain ⟨x, rfl⟩ := hsur y
  simp only [← hpT, eval, hqT, Measure.dirac_apply' _ (hS hB),
    Measure.dirac_apply' _ hB]
  simp [Set.indicator, Set.preimage]

end Langlands.KazhdanPatterson
