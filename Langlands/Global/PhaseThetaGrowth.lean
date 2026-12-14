import Langlands.Global.PhaseThetaMeasure
import Langlands.Global.UnitBallTemperateGrowth

/-! # Growth of theta measures restricted by a finite box -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {E H Y : Type*} [NormedAddCommGroup E] [AddCommGroup H]
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace Y]
    (Γ : AddSubgroup (E × H)) (ν : Measure Y) (A : Y → (E × H) ≃ᵐ (E × H)) (U : Set H)

local notation "P" => {γ : Γ // γ ≠ 0}

/-- The counting measure averaged over the parameters, restricted to a box
in the second factor and projected onto the first. -/
def thetaBoxMeasure : Measure E :=
  ((puncturedThetaMeasure Γ ν A).restrict (Prod.snd ⁻¹' U)).map Prod.fst

variable [Countable Γ] [MeasurableSingletonClass E] [MeasurableSingletonClass H]
    (hU : MeasurableSet U) (hsub : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ U)
    (hA : ∀ γ : Γ, Measurable fun y => A y γ)

omit [MeasurableSpace Y] in
include hsub in
private theorem count_translated_ball (x : E) (y : Y)
    (hy : ∀ γ δ : Γ, A y ((γ : E × H) - δ) = A y γ - A y δ) :
    Measure.count {γ : P | A y γ.val ∈ ball x 1 ×ˢ U} ≤
      Measure.count {γ : P | A y γ.val ∈ ball 0 2 ×ˢ U} + 1 := by
  let S := {γ : P | A y γ.val ∈ ball x 1 ×ˢ U}
  let T := {γ : P | A y γ.val ∈ ball 0 2 ×ˢ U}
  change Measure.count S ≤ Measure.count T + 1
  rcases S.eq_empty_or_nonempty with h | ⟨δ, hδ⟩
  · simp [h]
  let f : (S \ {δ} : Set P) → T := fun γ => by
    have hne : γ.val.val - δ.val ≠ 0 := sub_ne_zero.mpr (fun he => γ.property.2 (Subtype.ext he))
    refine ⟨⟨γ.val.val - δ.val, hne⟩, ?_⟩
    change A y ((γ.val.val : E × H) - δ.val) ∈ ball 0 2 ×ˢ U
    rw [hy]
    have hγ : A y γ.val.val ∈ ball x 1 ×ˢ U := γ.property.1
    have hd : A y δ.val ∈ ball x 1 ×ˢ U := hδ
    refine ⟨?_, hsub _ hγ.2 _ hd.2⟩
    rw [mem_ball, dist_zero_right, Prod.fst_sub, ← dist_eq_norm]
    exact (dist_triangle _ x _).trans_lt (by
      rw [dist_comm x]; exact (add_lt_add (mem_ball.mp hγ.1) (mem_ball.mp hd.1)).trans_eq (by norm_num))
  have hinj : Function.Injective f := by
    intro γ γ' he
    exact Subtype.ext (Subtype.ext (sub_left_injective (congrArg (fun z : T => z.val.val) he)))
  have hc : (S \ {δ}).encard ≤ T.encard := ENat.card_le_card_of_injective hinj
  rw [Measure.count_apply (to_countable S).measurableSet,
    Measure.count_apply (to_countable T).measurableSet, ← encard_sdiff_singleton_add_one hδ]
  exact_mod_cast add_le_add_left hc 1

include hU hA in
theorem thetaBoxMeasure_apply (s : Set E) (hs : MeasurableSet s) :
    thetaBoxMeasure Γ ν A U s = ∫⁻ y, Measure.count {γ : P | A y γ.val ∈ s ×ˢ U} ∂ν := by
  have hm : Measurable (fun p : Y × P => A p.1 p.2.val) :=
    measurable_from_prod_countable_left fun γ => hA γ.val
  rw [thetaBoxMeasure, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    show (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' U : Set (E × H)) = s ×ˢ U from rfl,
    puncturedThetaMeasure, Measure.map_apply hm (hs.prod hU), Measure.prod_apply (hm (hs.prod hU))]
  rfl

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure ν]

include hU hsub hA in
/-- Finiteness of the mass in a single ball suffices for temperate growth.
No bound on the norms of the transformations is needed. -/
theorem thetaBoxMeasure_hasTemperateGrowth
    (hadd : ∀ᵐ y ∂ν, ∀ γ δ : Γ, A y ((γ : E × H) - δ) = A y γ - A y δ)
    (hfin : thetaBoxMeasure Γ ν A U (ball 0 2) ≠ ⊤) :
    (thetaBoxMeasure Γ ν A U).HasTemperateGrowth := by
  refine hasTemperateGrowth_of_unitBall _ (ENNReal.add_ne_top.mpr ⟨hfin, measure_ne_top ν univ⟩) ?_
  intro x
  rw [thetaBoxMeasure_apply Γ ν A U hU hA _ measurableSet_ball,
    thetaBoxMeasure_apply Γ ν A U hU hA _ measurableSet_ball]
  refine (lintegral_mono_ae (hadd.mono fun y hy => count_translated_ball Γ A U hsub x y hy)).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]

end Langlands.Global.WeilSiegel
