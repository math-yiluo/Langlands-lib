import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Borel sections for continuous orbit maps -/

noncomputable section

set_option autoImplicit false

open Set TopologicalSpace MeasureTheory

namespace Langlands.Global.WeilSiegel

variable {H X : Type*} [TopologicalSpace H] [T2Space H] [MeasurableSpace X]

/-- Compact choices for which intersection with a fixed closed set can be
tested measurably. -/
def HasCompactChoices (R : X → Set H) : Prop :=
  (∀ x, IsCompact (R x)) ∧ (∀ x, (R x).Nonempty) ∧
  ∀ C : Set H, IsClosed C → MeasurableSet {x | (R x ∩ C).Nonempty}

open Classical in
private def refineChoice (R : X → Set H) (C : Set H) (x : X) : Set H :=
  if (R x ∩ C).Nonempty then R x ∩ C else R x

omit [TopologicalSpace H] [T2Space H] [MeasurableSpace X] in
private theorem refineChoice_subset (R : X → Set H) (C : Set H) (x : X) :
    refineChoice R C x ⊆ R x := by
  unfold refineChoice
  split
  · exact inter_subset_left
  · exact Subset.rfl

omit [T2Space H] in
private theorem refineChoice_compact {R : X → Set H} (h : HasCompactChoices R)
    {C : Set H} (hC : IsClosed C) : HasCompactChoices (refineChoice R C) := by
  refine ⟨fun x => ?_, fun x => ?_, fun A hA => ?_⟩
  · unfold refineChoice
    split
    · exact (h.1 x).inter_right hC
    · exact h.1 x
  · unfold refineChoice
    split
    · assumption
    · exact h.2.1 x
  · have he : {x | (refineChoice R C x ∩ A).Nonempty} =
        {x | (R x ∩ (C ∩ A)).Nonempty} ∪
        ({x | (R x ∩ A).Nonempty} \ {x | (R x ∩ C).Nonempty}) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_sdiff, refineChoice, ← inter_assoc]
      split_ifs with hx
      · simp [hx]
      · simp only [hx, not_false_eq_true, and_true, iff_or_self]
        exact fun hn => hn.mono (inter_subset_inter inter_subset_left Subset.rfl)
    rw [he]
    exact (h.2.2 _ (hC.inter hA)).union ((h.2.2 _ hA).diff (h.2.2 _ hC))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Select a point by successively avoiding each basic open set whenever possible. -/
theorem HasCompactChoices.select {R : X → Set H} (h : HasCompactChoices R) :
    ∃ c : X → H, Measurable c ∧ ∀ x, c x ∈ R x := by
  classical
  obtain ⟨U, hU⟩ := ((countable_countableBasis H).insert ∅).exists_eq_range
    (insert_nonempty _ _)
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    have hn : U n ∈ insert ∅ (countableBasis H) := hU.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with he | hb
    · rw [he]; exact isOpen_empty
    · exact isOpen_of_mem_countableBasis hb
  let S : ℕ → X → Set H := Nat.rec R (fun n Y => refineChoice Y (U n)ᶜ)
  have hs : ∀ n, HasCompactChoices (S n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact refineChoice_compact ih (ho n).isClosed_compl
  have hn : ∀ x, (⋂ n, S n x).Nonempty := fun x =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => S n x)
      (fun n => refineChoice_subset (S n) (U n)ᶜ x) (fun n => (hs n).2.1 x)
      (h.1 x) (fun n => ((hs n).1 x).isClosed)
  choose c hc using hn
  refine ⟨c, ?_, fun x => mem_iInter.mp (hc x) 0⟩
  rw [BorelSpace.measurable_eq (α := H), (isBasis_countableBasis H).borel_eq_generateFrom]
  apply measurable_generateFrom
  intro A hA
  have hA' : A ∈ range U := hU ▸ mem_insert_of_mem _ hA
  obtain ⟨n, rfl⟩ := hA'
  have he : c ⁻¹' (U n)ᶜ = {x | (S n x ∩ (U n)ᶜ).Nonempty} := by
    ext x
    refine ⟨fun hx => ⟨c x, mem_iInter.mp (hc x) n, hx⟩, fun hx => ?_⟩
    have ht : c x ∈ refineChoice (S n) (U n)ᶜ x := mem_iInter.mp (hc x) (n+1)
    change (S n x ∩ (U n)ᶜ).Nonempty at hx
    rw [refineChoice, ite_eq_left hx] at ht
    exact ht.2
  rw [preimage_compl] at he
  have hm := ((hs n).2.2 _ (ho n).isClosed_compl).compl
  rwa [← he, compl_compl] at hm

variable [Nonempty H] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

private theorem compact_image_section (p : H → X) (hp : Continuous p)
    {K : Set H} (hK : IsCompact K) : ∃ c : X → H, Measurable c ∧ ∀ x ∈ p '' K, p (c x) = x := by
  classical
  let a := Classical.choice (inferInstance : Nonempty H)
  let R : X → Set H := fun x => if x ∈ p '' K then K ∩ p ⁻¹' {x} else {a}
  have h : HasCompactChoices R := by
    refine ⟨fun x => ?_, fun x => ?_, fun C hC => ?_⟩
    · unfold R
      split
      · exact hK.inter_right (isClosed_singleton.preimage hp)
      · exact isCompact_singleton
    · unfold R
      split
      · next hx =>
          obtain ⟨y,hy,he⟩ := hx
          exact ⟨y,hy,he⟩
      · exact singleton_nonempty _
    · have he : {x | (R x ∩ C).Nonempty} =
          (p '' (K ∩ C)) ∪ ((p '' K)ᶜ ∩ {x | a ∈ C}) := by
        ext x
        by_cases hx : x ∈ p '' K
        · simp only [mem_ofPred_eq, R, mem_union, mem_inter_iff, mem_compl_iff,
            hx, not_true_eq_false, false_and, or_false]
          exact ⟨fun ⟨y,⟨hy,hp'⟩,hc⟩ => ⟨y,⟨hy,hc⟩,hp'⟩,
            fun ⟨y,⟨hy,hc⟩,hp'⟩ => ⟨y,⟨hy,hp'⟩,hc⟩⟩
        · have hn := mt (image_mono (f := p) (inter_subset_left (s := K) (t := C))
              (a := x)) hx
          simp only [mem_ofPred_eq, R, mem_union, hn, false_or, mem_inter_iff,
            mem_compl_iff, hx, not_false_eq_true, true_and]
          exact ⟨fun ⟨y,hy,hc⟩ => (mem_singleton_iff.mp hy) ▸ hc, fun hc => ⟨a,rfl,hc⟩⟩
      rw [he]
      exact ((hK.inter_right hC).image hp).isClosed.measurableSet.union
        ((hK.image hp).isClosed.measurableSet.compl.inter (MeasurableSet.const _))
  obtain ⟨c,hc,hr⟩ := h.select
  refine ⟨c,hc,fun x hx => ?_⟩
  have hx' := hr x
  rw [show R x = _ from ite_eq_left hx] at hx'
  exact hx'.2

/-- A continuous map from a nonempty second countable σ-compact Hausdorff space
into a Hausdorff space admits a Borel section on its image, defined measurably
even off the image. -/
theorem exists_measurable_orbit_section [SigmaCompactSpace H] (p : H → X) (hp : Continuous p) :
    ∃ c : X → H, Measurable c ∧ ∀ x ∈ range p, p (c x) = x := by
  classical
  choose c hc he using fun n => compact_image_section p hp (isCompact_compactCovering H n)
  have hR : range p = ⋃ n, p '' compactCovering H n := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ]
  have hm : ∀ n, MeasurableSet (p '' compactCovering H n) := fun n =>
    ((isCompact_compactCovering H n).image hp).isClosed.measurableSet
  have hr : MeasurableSet (range p) := hR.symm ▸ MeasurableSet.iUnion hm
  let P (n : ℕ) (x : X) := x ∈ p '' compactCovering H n ∨ x ∉ range p
  have ht : ∀ x, ∃ n, P n x := by
    intro x
    by_cases hx : x ∈ range p
    · rw [hR] at hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨n,.inl hn⟩
    · exact ⟨0,.inr hx⟩
  exact ⟨_, Measurable.find (p := P) hc (fun n => (hm n).union hr.compl) ht,
    fun x hx => he _ x ((Nat.find_spec (ht x)).resolve_right (not_not.mpr hx))⟩

end Langlands.Global.WeilSiegel
