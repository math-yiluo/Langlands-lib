import Langlands.Analysis.Local.OpenHomWeilProjection

/-! # Interchanging a quotient average and a kernel integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  {R : Subgroup J} [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace (LeftQuotient R)] [BorelSpace (LeftQuotient R)]
  {μJ : Measure J} [μJ.IsHaarMeasure] {μR : Measure R} [μR.IsHaarMeasure]
  [μR.IsMulRightInvariant] {ν : Measure (LeftQuotient R)}

/-- Averaging an integrand against the subgroup before multiplying by a
normalizing density recovers its integral on the whole group. -/
theorem IsCompatible.lintegral_average_mul_normalizer (hν : IsCompatible R μJ μR ν)
    (hR : IsClosed (R : Set J)) {ρ : J → ℝ≥0∞} (hρ : IsNormalizingFunction R μR ρ)
    {f : J → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ j, (∫⁻ r : R, f (r.val * j) ∂μR) * ρ j ∂μJ = ∫⁻ j, f j ∂μJ := by
  have : LocallyCompactSpace R := hR.locallyCompactSpace
  have : SecondCountableTopology R := TopologicalSpace.Subtype.secondCountableTopology (R : Set J)
  have hm : Measurable (quotientAverageENNReal R μR f) := by
    apply (measurable_quotient_iff R hR _).mpr
    change Measurable (fun j : J => ∫⁻ r : R, f (r.val * j) ∂μR)
    exact Measurable.lintegral_prod_right (hf.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable)
  exact (hν.lintegral_eq_lintegral_mul_comp hR hρ hm).symm.trans
    (hν.lintegral_eq_lintegral_quotientAverageENNReal hR f hf).symm

variable {T Y : Type*}
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
  [LocallyCompactSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {p : T →* Y} {S : Subgroup T} [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
  {μT : Measure T} [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
  {μY : Measure Y} [μY.IsHaarMeasure]
  {μS : Measure S} [μS.IsHaarMeasure] [μS.IsMulRightInvariant]

/-- A nonnegative function on `T × J` balanced under the two subgroup
translations, with prescribed averages along the two factors. -/
structure IsBalancedAverage (p : T →* Y) (μT : Measure T) (μJ : Measure J)
    (e : S → R) (F : T → J → ℝ≥0∞) (u : LeftQuotient R → ℝ≥0∞) (v : Y → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry F)
  balanced : ∀ t s j, F (t * s.val) j = F t ((e s).val * j)
  left : ∀ j, u (leftQuotientMap R j) = ∫⁻ t, F t j ∂μT
  right : ∀ t, v (p t) = ∫⁻ j, F t j ∂μJ

/-- Integrating the two averages gives the same answer when the subgroup
measures match. No section of either quotient is needed. -/
theorem IsBalancedAverage.lintegral_eq (hp : IsWeilProjection p S μT μY μS)
    (hS : IsClosed (S : Set T)) (hs : Function.Surjective p)
    (hν : IsCompatible R μJ μR ν) (hR : IsClosed (R : Set J))
    {e : S → R} (he : MeasurePreserving e μS μR)
    {F : T → J → ℝ≥0∞} {u : LeftQuotient R → ℝ≥0∞} {v : Y → ℝ≥0∞}
    (h : IsBalancedAverage p μT μJ e F u v) :
    ∫⁻ z, u z ∂ν = ∫⁻ y, v y ∂μY := by
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set T)
  obtain ⟨ρ₀, -, hρ, -⟩ := exists_continuous_isNormalizingFunction R hR μR
  let ρ := fun j => (ρ₀ j : ℝ≥0∞)
  have hm : Measurable fun z : T × J => F z.1 z.2 * ρ z.2 :=
    h.measurable.mul (hρ.measurable.comp measurable_snd)
  have hu : Measurable u := by
    apply (measurable_quotient_iff R hR _).mpr
    rw [show u ∘ leftQuotientMap R = fun j => ∫⁻ t, F t j ∂μT from funext h.left]
    exact Measurable.lintegral_prod_left h.measurable
  obtain ⟨a, -, ha, hi⟩ := hp.exists_lintegral_right hS (Measurable.lintegral_prod_right' (ν := μJ) hm)
  calc
    _ = ∫⁻ j, (∫⁻ t, F t j ∂μT) * ρ j ∂μJ := by
      rw [hν.lintegral_eq_lintegral_mul_comp hR hρ hu]
      simp_rw [h.left, ρ]
    _ = ∫⁻ j, ∫⁻ t, F t j * ρ j ∂μT ∂μJ := by
      refine lintegral_congr fun j => ?_
      exact (lintegral_mul_const _ (h.measurable.comp (measurable_id.prodMk measurable_const))).symm
    _ = ∫⁻ t, ∫⁻ j, F t j * ρ j ∂μJ ∂μT := (lintegral_lintegral_swap hm.aemeasurable).symm
    _ = ∫⁻ y, a y ∂μY := hi
    _ = _ := by
      refine lintegral_congr fun y => ?_
      obtain ⟨t, rfl⟩ := hs y
      have ht : Measurable (F t) := h.measurable.comp (measurable_const.prodMk measurable_id)
      have hm' : Measurable fun z : S × J => F (t * z.1.val) z.2 * ρ z.2 :=
        hm.comp (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd).measurable)
      rw [ha, h.right, ← hν.lintegral_average_mul_normalizer hR hρ ht]
      refine (lintegral_lintegral_swap hm'.aemeasurable).trans ?_
      refine lintegral_congr fun j => ?_
      have hr : Measurable fun r : R => F t (r.val * j) :=
        ht.comp (continuous_subtype_val.mul_const j).measurable
      simp_rw [h.balanced]
      have hre : Measurable fun s => F t ((e s).val * j) := hr.comp he.measurable
      rw [lintegral_mul_const _ hre, ← lintegral_map hr he.measurable, he.map_eq]

end Langlands.QuotientIntegration
