import Langlands.Covering.KazhdanPatterson.KPLeviCompactFactors
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Integral.Pi

/-! # Factorization of Levi action averages -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {M : Type} [Group M] [MeasurableSpace M] (ρ : Representation ℂ M E)
  (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hm : ∀ x, StronglyMeasurable fun g => ρ g x)

/-- Vectorwise integration of a norm preserving action against a finite measure. -/
def blockActionAverage (μ : Measure M) [IsFiniteMeasure μ] : E →L[ℂ] E :=
  integratedIsometricAction μ (boundedAction ρ hn) hn (fun x => (hm x).aestronglyMeasurable)
    (fun _ => 1) (integrable_const _)

namespace blockActionAverage
variable {X Y H : Type} [MeasurableSpace X] [MeasurableSpace Y] [Group H]
  (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {p : X → M} {q : Y → M}

theorem apply (η : Measure M) [IsFiniteMeasure η] (x : E) :
    blockActionAverage ρ hn hm η x = ∫ g, ρ g x ∂η := by
  change (∫ g, (1 : ℂ) • ρ g x ∂η) = _
  simp only [one_smul]

theorem map_apply (hp : Measurable p) (x : E) :
    blockActionAverage ρ hn hm (μ.map p) x = ∫ t, ρ (p t) x ∂μ := by
  rw [apply, integral_map hp.aemeasurable (hm x).aestronglyMeasurable]

include hn hm in
omit [CompleteSpace E] in
theorem integrable (hp : Measurable p) (x : E) : Integrable (fun t => ρ (p t) x) μ :=
  (integrable_const ‖x‖).mono' ((hm x).comp_measurable hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (hn _ _).le)

theorem prod {r : X × Y → M} (hp : Measurable p) (hq : Measurable q) (hr : Measurable r)
    (he : ∀ a b, r (a,b) = p a * q b) :
    blockActionAverage ρ hn hm ((μ.prod ν).map r) =
      blockActionAverage ρ hn hm (μ.map p) ∘L blockActionAverage ρ hn hm (ν.map q) := by
  ext x
  rw [map_apply ρ hn hm _ hr, integral_prod _ (integrable ρ hn hm _ hr x),
    ContinuousLinearMap.comp_apply, map_apply ρ hn hm _ hp, map_apply ρ hn hm _ hq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simpa only [he, map_mul, Module.End.mul_apply, boundedAction_apply] using
    (boundedAction ρ hn (p t)).integral_comp_comm (integrable ρ hn hm ν hq x)

theorem bicommutant (hp : Measurable p) (j : H →* M) (h : ∀ t, p t ∈ j.range) :
    InActionBicommutant (ρ.comp j) (blockActionAverage ρ hn hm (μ.map p)) := by
  intro A hA x
  rw [map_apply ρ hn hm _ hp, map_apply ρ hn hm _ hp,
    ← A.integral_comp_comm (integrable ρ hn hm μ hp x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  obtain ⟨g,hg⟩ := h t
  change ρ (p t) (A x) = A (ρ (p t) x)
  rw [← hg]
  exact (hA g x).symm

theorem factors_of_commute (hp : Measurable p) (j : H →* M)
    (h : ∀ t g, Commute (p t) (j g)) :
    FactorsForAction (ρ.comp j) (blockActionAverage ρ hn hm (μ.map p)) := by
  apply FactorsForAction.of_commutes
  intro g x
  change blockActionAverage ρ hn hm (μ.map p) (ρ (j g) x) = boundedAction ρ hn (j g) _
  rw [map_apply ρ hn hm _ hp, map_apply ρ hn hm _ hp,
    ← (boundedAction ρ hn (j g)).integral_comp_comm (integrable ρ hn hm μ hp x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change ρ (p t) (ρ (j g) x) = ρ (j g) (ρ (p t) x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply,
    ← map_mul, ← map_mul, (h t g).eq]

/-- Split off one coordinate of an independent product measure. The single
coordinate maps into the specified subgroup and its complement centralizes it. -/
theorem factors_pi {k : ℕ} {D : Fin k → Type} [∀ i, Group (D i)]
    [∀ i, MeasurableSpace (D i)] (δ : ∀ i, Measure (D i)) [∀ i, IsFiniteMeasure (δ i)]
    (α : (∀ i, D i) →* M) (hα : Measurable α) (i : Fin k) (j : H →* M)
    (hs : ∀ t, α (Pi.mulSingle i t) ∈ j.range)
    (hc : ∀ a, a i = 1 → ∀ g, Commute (α a) (j g)) :
    FactorsForAction (ρ.comp j) (blockActionAverage ρ hn hm ((Measure.pi δ).map α)) := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    let R := ∀ l, D (i.succAbove l)
    let e := (MeasurableEquiv.piFinSuccAbove D i).symm
    let σ := Measure.pi fun l => δ (i.succAbove l)
    let a : D i → ∀ t, D t := fun t => Pi.mulSingle i t
    let b : R → ∀ t, D t := fun u => e (1,u)
    have ha : Measurable a := by
      apply measurable_pi_iff.mpr
      intro l
      by_cases h : l = i
      · subst l; simp only [a, Pi.mulSingle_eq_same]; exact measurable_id
      simp only [a, Pi.mulSingle_eq_of_ne h]
      exact measurable_const
    have hb : Measurable b := e.measurable.comp (measurable_const.prodMk measurable_id)
    have hbi (u : R) : b u i = 1 := i.insertNth_apply_same _ _
    have he (t : D i) (u : R) : e (t,u) = a t * b u := by
      apply funext
      rw [i.forall_iff_succAbove]
      refine ⟨?_,fun m => ?_⟩
      · change i.insertNth t u i = a t i * b u i
        simp [a,hbi]
      · change i.insertNth t u (i.succAbove m) = a t (i.succAbove m) * i.insertNth 1 u (i.succAbove m)
        simp [a]
    have hmap : (Measure.pi δ).map α = ((δ i).prod σ).map (α ∘ e) := by
      rw [← Measure.map_map hα e.measurable]
      exact congrArg (Measure.map α) (measurePreserving_piFinSuccAbove δ i).symm.map_eq.symm
    have heq : blockActionAverage ρ hn hm ((Measure.pi δ).map α) =
        blockActionAverage ρ hn hm (((δ i).prod σ).map (α ∘ e)) := by
      ext x
      rw [apply, apply, hmap]
    rw [heq,prod ρ hn hm _ _ (hα.comp ha) (hα.comp hb) (hα.comp e.measurable)
      (fun t u => by simp only [Function.comp_apply,he,map_mul])]
    exact (bicommutant ρ hn hm _ (hα.comp ha) j hs).factors.comp
      (factors_of_commute ρ hn hm _ (hα.comp hb) j (fun u => hc (b u) (hbi u)))

/-- A nonzero compact product average supplies the simultaneous test, allowing
an additional factor acting through the common centralizer. -/
theorem compactBlockTest {k : ℕ} {D G : Fin k → Type} [∀ i, Group (D i)] [∀ i, Group (G i)]
    [∀ i, MeasurableSpace (D i)] (δ : ∀ i, Measure (D i)) [∀ i, IsFiniteMeasure (δ i)]
    (α : (∀ i, D i) →* M) (hα : Measurable α) (j : ∀ i, G i →* M)
    (hs : ∀ i t, α (Pi.mulSingle i t) ∈ (j i).range)
    (hc : ∀ i a, a i = 1 → ∀ g, Commute (α a) (j i g))
    (hcomm : ∀ i l, i ≠ l → ∀ g h, Commute (j i g) (j l h))
    (hp : Measurable p) (hz : ∀ i t g, Commute (p t) (j i g))
    {r : X × (∀ i, D i) → M} (hr : Measurable r) (he : ∀ a b, r (a,b) = p a * α b)
    (ht : IsCompactOperator (blockActionAverage ρ hn hm ((μ.prod (Measure.pi δ)).map r)))
    (ht0 : blockActionAverage ρ hn hm ((μ.prod (Measure.pi δ)).map r) ≠ 0) :
    HasCompactBlockTest (fun i => ρ.comp (j i)) := by
  refine .of_factors (fun _ _ _ => hn _ _) ?_ ht ht0 ?_
  · intro i l hil g h x
    exact DFunLike.congr_fun ((hcomm i l hil g h).map ρ).eq x
  · intro i
    rw [prod ρ hn hm _ _ hp hα hr he]
    exact (factors_of_commute ρ hn hm μ hp (j i) (hz i)).comp
      (factors_pi ρ hn hm δ α hα i (j i) (hs i) (hc i))

end blockActionAverage
end Langlands.KazhdanPatterson
