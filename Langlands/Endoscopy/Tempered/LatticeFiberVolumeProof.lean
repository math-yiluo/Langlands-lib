import Langlands.Endoscopy.Tempered.LatticeFiberVolumeStatement
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Fiber volumes by translation and Tonelli's theorem -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory
open scoped ENNReal

namespace LatticeFiberVolume

variable {Y B : Type*} [AddCommGroup Y] [AddCommGroup B]
    {C : B →+ Y} {R : Y →+ B} {L : AddSubgroup Y} {T : AddSubgroup B}

theorem mem_iff {x : Y} : x ∈ latticeWithFiber C R L T ↔
    (∃ b, x - C b ∈ L) ∧ R x ∈ T := by
  change x ∈ L ⊔ C.range ∧ R x ∈ T ↔ _
  rw [AddSubgroup.mem_sup]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨y, hy, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, by simpa⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, hb, C b, ⟨b, rfl⟩, sub_add_cancel _ _⟩

private theorem image_eq (hRC : Function.LeftInverse R C) :
    (fun p : Y × B => p.1 + C (p.2 - R p.1)) '' ((L : Set Y) ×ˢ (T : Set B)) =
      (latticeWithFiber C R L T : Set Y) := by
  ext x
  rw [SetLike.mem_coe, mem_iff]
  constructor
  · rintro ⟨⟨y,b⟩, ⟨hy,hb⟩, rfl⟩
    exact ⟨⟨b - R y, by simpa⟩, by simpa only [map_add, hRC _, add_sub_cancel,
      SetLike.mem_coe] using hb⟩
  · rintro ⟨⟨b, hb⟩, hx⟩
    exact ⟨(x - C b, R x), ⟨hb,hx⟩, by simp [hRC _]⟩

end LatticeFiberVolume

open LatticeFiberVolume

theorem latticeFiberVolume : LatticeFiberVolumeStatement := by
  intro Y _ _ _ _ _ _ _ B _ _ _ _ _ _ _ μ _ ν _ C R L T hC hR hRC hLo hLc hTo hTc A
  have ho : IsOpen ((L ⊔ C.range : AddSubgroup Y) : Set Y) :=
    AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hLo.mem_nhds L.zero_mem)
      (show L ≤ L ⊔ C.range from le_sup_left))
  have hAo : IsOpen (A : Set Y) := ho.inter (hTo.preimage hR)
  have hAc : IsCompact (A : Set Y) := by
    rw [show (A : Set Y) = _ from (image_eq (L := L) (T := T) hRC).symm]
    exact (hLc.prod hTc).image (continuous_fst.add (hC.comp
      (continuous_snd.sub (hR.comp continuous_fst))))
  refine ⟨hAo, hAc, ?_⟩
  let K := L.comap C
  have hKm : MeasurableSet (K : Set B) := (hLo.preimage hC).measurableSet
  let f (x : Y) (b : B) := (T : Set B).indicator (fun _ => (1 : ℝ≥0∞)) (R x) *
    (L : Set Y).indicator (fun _ => (1 : ℝ≥0∞)) (x - C b)
  let g (x : Y) (b : B) := (T : Set B).indicator (fun _ => (1 : ℝ≥0∞)) (R x + b) *
    (L : Set Y).indicator (fun _ => (1 : ℝ≥0∞)) x
  have hmT : Measurable ((T : Set B).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hTo.measurableSet
  have hmL : Measurable ((L : Set Y).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hLo.measurableSet
  have hfm : Measurable (Function.uncurry f) :=
    (hmT.comp (hR.measurable.comp measurable_fst)).mul
      (hmL.comp (measurable_fst.sub (hC.measurable.comp measurable_snd)))
  have hgm : Measurable (Function.uncurry g) :=
    (hmT.comp ((hR.measurable.comp measurable_fst).add measurable_snd)).mul
      (hmL.comp measurable_fst)
  have hf (x : Y) : (∫⁻ b, f x b ∂ν) = (A : Set Y).indicator (fun _ => ν (K : Set B)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      obtain ⟨⟨b₀,hb₀⟩,hT⟩ := mem_iff.mp hx
      rw [← lintegral_add_left_eq_self (μ := ν) (f x) b₀, ← lintegral_indicator_one hKm]
      refine lintegral_congr fun b => ?_
      have hb : x - C (b₀ + b) ∈ L ↔ b ∈ K := by
        rw [map_add, ← sub_sub]
        exact ⟨fun h => show C b ∈ L by simpa using L.sub_mem hb₀ h, L.sub_mem hb₀⟩
      simp only [f, Set.indicator_of_mem hT, one_mul]
      by_cases h : b ∈ K
      · rw [Set.indicator_of_mem (hb.mpr h), Set.indicator_of_mem h, Pi.one_apply]
      · rw [Set.indicator_of_notMem (mt hb.mp h), Set.indicator_of_notMem h]
    · rw [Set.indicator_of_notMem hx, ← lintegral_zero (μ := ν)]
      refine lintegral_congr fun b => ?_
      by_cases hT : R x ∈ T
      · have hb : x - C b ∉ L := fun h => hx (mem_iff.mpr ⟨⟨b,h⟩,hT⟩)
        simp [f, Set.indicator_of_notMem hb]
      · simp [f, Set.indicator_of_notMem hT]
  have hg (x : Y) : (∫⁻ b, g x b ∂ν) = (L : Set Y).indicator (fun _ => ν (T : Set B)) x := by
    by_cases hx : x ∈ L
    · simp only [g, Set.indicator_of_mem hx, mul_one]
      rw [lintegral_add_left_eq_self, lintegral_indicator_const hTo.measurableSet, one_mul]
    · simp [g, Set.indicator_of_notMem hx]
  have heq : (∫⁻ x, ∫⁻ b, f x b ∂ν ∂μ) = ∫⁻ x, ∫⁻ b, g x b ∂ν ∂μ := by
    rw [lintegral_lintegral_swap hfm.aemeasurable, lintegral_lintegral_swap hgm.aemeasurable]
    refine lintegral_congr fun b => ?_
    rw [← lintegral_add_right_eq_self (μ := μ) (fun x => f x b) (C b)]
    simp only [f, g, map_add, hRC _, add_sub_cancel_right]
  simp only [hf, hg, lintegral_indicator_const hAo.measurableSet,
    lintegral_indicator_const hLo.measurableSet] at heq
  rw [mul_comm, mul_comm (μ.real (L : Set Y))]
  simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal heq

end Langlands.Endoscopy.Tempered
