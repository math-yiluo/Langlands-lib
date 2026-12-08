import Langlands.Analysis.CountableBranchPushforward
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Pushforward through local branches on an open set -/

namespace Langlands.Analysis

open Set MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MeasurableSpace Y]

/-- **Pushforward from an open set through local branches.** Let every point of the open set `S`
have an open neighbourhood on which `p` is a measurable embedding pushing `μ` forward to `ν`
on the image, and let every fibre of `p` over `p '' S` meet `S` in exactly `d > 0` points. Then
`p` pushes `μ` restricted to `S` forward to `d` times `ν` restricted to `p '' S`. -/
theorem map_restrict_eq_smul_of_locally (p : X → Y) (hp : Measurable p) (μ : Measure X)
    (ν : Measure Y) {S : Set X} (hS : IsOpen S)
    (hlocal : ∀ x ∈ S, ∃ s : Set X, x ∈ s ∧ IsOpen s ∧
      MeasurableEmbedding (fun z : s => p z) ∧ (μ.restrict s).map p = ν.restrict (p '' s))
    {d : ℕ} (hd : 0 < d) (hfiber : ∀ y ∈ p '' S, Nat.card {x // x ∈ S ∧ p x = y} = d) :
    (μ.restrict S).map p = (d : ℝ≥0∞) • ν.restrict (p '' S) := by
  have hSm : MeasurableSet S := hS.measurableSet
  have hval : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hSm
  have hμ' : (μ.comap Subtype.val).map (Subtype.val : S → X) = μ.restrict S := by
    rw [hval.map_comap, Subtype.range_coe]
  have key := map_eq_smul_restrict_range_of_locally (X := S) (p ∘ Subtype.val)
    (μ.comap Subtype.val) ν (hp.comp hval.measurable) ?_ hd ?_
  · rw [← hμ', Measure.map_map hp hval.measurable, key, range_comp, Subtype.range_coe]
  · rintro ⟨x, hx⟩
    obtain ⟨s, hxs, hso, hemb, hmap⟩ := hlocal x hx
    have hsm : MeasurableSet s := hso.measurableSet
    set s' : Set S := Subtype.val ⁻¹' s with hs'
    have hs'm : MeasurableSet s' := measurable_subtype_coe hsm
    have hval' : MeasurableEmbedding (fun w : s' => ((w : S) : X)) :=
      hval.comp (MeasurableEmbedding.subtype_coe hs'm)
    -- images of subsets of `s'`
    have himg : ∀ T : Set s', (fun w : s' => (p ∘ Subtype.val) (w : S)) '' T =
        (fun z : s => p z) '' (Subtype.val ⁻¹' ((fun w : s' => ((w : S) : X)) '' T)) := by
      intro T
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨(w : S), w.2⟩, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨w, hw, hwz⟩, rfl⟩
        exact ⟨w, hw, congrArg p hwz⟩
    refine ⟨s', hxs, hso.preimage continuous_subtype_val, ?_, ?_⟩
    · refine ⟨?_, hp.comp (hval'.measurable), ?_⟩
      · intro w₁ w₂ hw
        have h1 : (⟨(w₁ : S), w₁.2⟩ : s) = ⟨(w₂ : S), w₂.2⟩ := hemb.injective hw
        have h2 : ((w₁ : S) : X) = ((w₂ : S) : X) := congrArg (fun z : s => (z : X)) h1
        exact Subtype.ext (Subtype.ext h2)
      · intro T hT
        rw [himg T]
        exact hemb.measurableSet_image' (measurable_subtype_coe (hval'.measurableSet_image' hT))
    · ext B hB
      have hSs : MeasurableSet (p '' (s ∩ S)) := by
        have h := hemb.measurableSet_image' (measurable_subtype_coe hSm : MeasurableSet
          (Subtype.val ⁻¹' S : Set s))
        convert h using 1
        ext y
        constructor
        · rintro ⟨z, ⟨hzs, hzS⟩, rfl⟩
          exact ⟨⟨z, hzs⟩, hzS, rfl⟩
        · rintro ⟨z, hzS, rfl⟩
          exact ⟨z, ⟨z.2, hzS⟩, rfl⟩
      have himS : (p ∘ Subtype.val) '' s' = p '' (s ∩ S) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, ⟨hz, z.2⟩, rfl⟩
        · rintro ⟨z, ⟨hzs, hzS⟩, rfl⟩
          exact ⟨⟨z, hzS⟩, hzs, rfl⟩
      have hinj : InjOn p s := fun a ha b hb hab =>
        congrArg Subtype.val (hemb.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
      have hpre : p ⁻¹' (B ∩ p '' (s ∩ S)) ∩ s = Subtype.val '' ((p ∘ Subtype.val) ⁻¹' B ∩ s') := by
        ext z
        constructor
        · rintro ⟨⟨hzB, w, ⟨hws, hwS⟩, hwz⟩, hzs⟩
          have : w = z := hinj hws hzs hwz
          subst this
          exact ⟨⟨w, hwS⟩, ⟨hzB, hws⟩, rfl⟩
        · rintro ⟨w, ⟨hwB, hws⟩, rfl⟩
          exact ⟨⟨hwB, (w : X), ⟨hws, w.2⟩, rfl⟩, hws⟩
      have h1 := congrArg (fun m => m (B ∩ p '' (s ∩ S))) hmap
      rw [Measure.map_apply hp (hB.inter hSs), Measure.restrict_apply (hp (hB.inter hSs)),
        Measure.restrict_apply (hB.inter hSs), inter_assoc,
        inter_eq_left.2 (image_mono inter_subset_left), hpre] at h1
      rw [Measure.map_apply (hp.comp hval.measurable) hB,
        Measure.restrict_apply ((hp.comp hval.measurable) hB),
        hval.comap_apply, Measure.restrict_apply hB, himS, h1]
  · rintro y ⟨⟨x, hx⟩, -, rfl⟩
    rw [← hfiber (p x) ⟨x, hx, rfl⟩]
    exact Nat.card_congr
      { toFun := fun z => ⟨(z.1 : X), z.1.2, z.2⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

end Langlands.Analysis
