import Langlands.Ngo.Nonstandard.HaarTransport

/-! # Transport of Haar measure along a local group isomorphism -/

open MeasureTheory MeasureTheory.Measure Topology TopologicalSpace Set

namespace Langlands.Ngo.Nonstandard

universe u v

section Comparison

variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [T2Space H]
  {f : G →* H} {U : OpenSubgroup G}

/-- The restriction to the compact open subgroup is an open embedding into the target. -/
lemma IsCompactOpenIso.openEmbedding (hU : IsCompactOpenIso f U) :
    IsOpenEmbedding (f.comp (SubgroupClass.subtype U)) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.2.1
  have hc : Continuous (f.comp (SubgroupClass.subtype U)) := hU.1.comp continuous_subtype_val
  have hi : Function.Injective (f.comp (SubgroupClass.subtype U)) :=
    fun x y h => Subtype.ext (hU.2.2.1 x.property y.property h)
  refine ⟨(hc.isClosedEmbedding hi).toIsEmbedding, ?_⟩
  change IsOpen (range ((U : Set G).domRestrict f))
  rw [range_domRestrict]
  exact hU.2.2.2

private lemma image_of_part {s : Set G} (hs : s ⊆ (U : Set G)) :
    (SubgroupClass.subtype U) '' ((SubgroupClass.subtype U) ⁻¹' s) = s := by
  apply image_preimage_eq_of_subset
  exact fun x hx => ⟨⟨x, hs hx⟩, rfl⟩

/-- Open subsets of the witnessing subgroup have open image. -/
lemma IsCompactOpenIso.isOpen_image (hU : IsCompactOpenIso f U) {s : Set G}
    (ho : IsOpen s) (hs : s ⊆ (U : Set G)) : IsOpen (f '' s) := by
  have h := hU.openEmbedding.isOpenMap _ (ho.preimage (continuous_subtype_val (p := (· ∈ U))))
  change IsOpen ((f ∘ (SubgroupClass.subtype U)) '' ((SubgroupClass.subtype U) ⁻¹' s)) at h
  rwa [image_comp, image_of_part hs] at h

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure G} {ν : Measure H}

/-- A single open subgroup inside `U` fixes the scale of both pullbacks to `U`. -/
private lemma compare_on_subgroup [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hU : IsCompactOpenIso f U) {W : OpenSubgroup G} (hW : W ≤ U)
    (hm : μ (W : Set G) = ν (f '' (W : Set G))) {s : Set G} (hs : s ⊆ (U : Set G)) :
    μ s = ν (f '' s) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.2.1
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  let i := SubgroupClass.subtype U
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding (f.comp i) := hU.openEmbedding
  have := IsHaarMeasure.comap (mH := inferInstance) μ hi
  have := IsHaarMeasure.comap (mH := inferInstance) ν hj
  let K : PositiveCompacts U :=
    ⟨⟨i ⁻¹' (W : Set G), (W.isClosed.preimage hi.continuous).isCompact⟩,
      by rw [(W.isOpen.preimage hi.continuous).interior_eq]; exact ⟨1, W.one_mem⟩⟩
  have compare (A : Set G) (hA : A ⊆ (U : Set G)) :
      μ.comap i (i ⁻¹' A) = ν.comap (f.comp i) (i ⁻¹' A) ↔ μ A = ν (f '' A) := by
    rw [hi.measurableEmbedding.comap_apply, hj.measurableEmbedding.comap_apply]
    change μ (i '' (i ⁻¹' A)) = ν ((f ∘ i) '' (i ⁻¹' A)) ↔ _
    rw [image_comp, image_of_part hA]
  have hK : μ.comap i K = ν.comap (f.comp i) K := (compare W hW).mpr hm
  have heq : μ.comap i = ν.comap (f.comp i) := by
    rw [haarMeasure_unique (μ.comap i) K, haarMeasure_unique (ν.comap (f.comp i)) K, hK]
  apply (compare s hs).mp
  rw [heq]

/-- Matching on one subgroup gives agreement on all parts of every such subgroup. -/
lemma MatchesHaar.image_eq (h : MatchesHaar f μ ν) (hU : IsCompactOpenIso f U)
    {s : Set G} (hs : s ⊆ (U : Set G)) : μ s = ν (f '' s) := by
  obtain ⟨hμ, hν, V, hV, hm⟩ := h
  have hW := compare_on_subgroup hV le_rfl hm (s := ↑(U ⊓ V)) inf_le_right
  exact compare_on_subgroup hU inf_le_left hW hs

end Comparison

/-- Normalize Haar measure by prescribing a positive finite mass on a positive compact. -/
private lemma existsUnique_haar_mass {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (K : PositiveCompacts G) (c : ENNReal)
    (hc : c ≠ 0) (hfin : c ≠ ⊤) : ∃! μ : Measure G, μ.IsHaarMeasure ∧ μ K = c := by
  refine ⟨c • haarMeasure K, ⟨IsHaarMeasure.smul _ hc hfin, ?_⟩, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, haarMeasure_self, mul_one]
  · rintro μ ⟨hμ, hm⟩
    rw [haarMeasure_unique μ K, hm]

/-- A Haar measure on either group determines a unique matching Haar measure on the other. -/
theorem haarTransport {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) : HaarTransportStatement f := by
  rintro ⟨U, hU⟩
  have hne : (U : Set G).Nonempty := ⟨1, U.one_mem⟩
  have ho := hU.2.2.2
  have hc := hU.2.1.image hU.1
  let K : PositiveCompacts G := ⟨⟨U, hU.2.1⟩, by rw [U.isOpen.interior_eq]; exact hne⟩
  let L : PositiveCompacts H := ⟨⟨f '' (U : Set G), hc⟩, by rw [ho.interior_eq]; exact hne.image f⟩
  refine ⟨?_, ?_, fun μ ν h V hV s _ hs => h.image_eq hV hs⟩
  · intro μ hμ
    obtain ⟨ν, ⟨hν, hm⟩, uniq⟩ := existsUnique_haar_mass L (μ K)
      (U.isOpen.measure_pos μ hne).ne' hU.2.1.measure_ne_top
    refine ⟨ν, ⟨hμ, hν, U, hU, hm.symm⟩, fun ν' h => uniq ν' ?_⟩
    exact ⟨h.2.1, (h.image_eq hU (s := U) (Subset.refl _)).symm⟩
  · intro ν hν
    obtain ⟨μ, ⟨hμ, hm⟩, uniq⟩ := existsUnique_haar_mass K (ν L)
      (ho.measure_pos ν (hne.image f)).ne' hc.measure_ne_top
    refine ⟨μ, ⟨hμ, hν, U, hU, hm⟩, fun μ' h => uniq μ' ?_⟩
    exact ⟨h.1, h.image_eq hU (s := U) (Subset.refl _)⟩

end Langlands.Ngo.Nonstandard
