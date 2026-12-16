import Langlands.Ngo.Nonstandard.HaarTransportProof

/-! # Independence of Haar transport under a change of integral multiple -/

open MeasureTheory Set

namespace Langlands.Ngo.Nonstandard

universe u v

/-- The subgroup witnessing a match can be chosen inside any given open subgroup. -/
lemma MatchesHaar.exists_subgroup_le {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {f : G →* H} {μ : Measure G} {ν : Measure H} (h : MatchesHaar f μ ν) (A : OpenSubgroup G) :
    ∃ W : OpenSubgroup G, W ≤ A ∧ IsCompactOpenIso f W ∧ μ (W : Set G) = ν (f '' (W : Set G)) := by
  obtain ⟨U, hU, _⟩ := h.2.2
  let W := U ⊓ A
  have hw : (W : Set G) ⊆ U := inf_le_left
  exact ⟨W, inf_le_right, ⟨hU.1, hU.2.1.of_isClosed_subset W.isClosed hw,
    hU.2.2.1.mono hw, hU.isOpen_image W.isOpen hw⟩, h.image_eq hU hw⟩

/-- Postcomposition with a power that acts bijectively on a compact open subgroup
preserves and reflects the match. -/
lemma IsLocalPowerAutomorphism.matchesHaar_iff {G : Type u} {H : Type v} [Group G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {m : ℕ} (hm : IsLocalPowerAutomorphism H m) {f : G →* H} (hf : Continuous f)
    (μ : Measure G) (ν : Measure H) :
    MatchesHaar f μ ν ↔ MatchesHaar ((powMonoidHom m).comp f) μ ν := by
  let p : H →* H := powMonoidHom m
  obtain ⟨V, hc, hb⟩ := hm
  have hp : Continuous p := continuous_id.pow m
  have he : p '' (V : Set H) = (V : Set H) := hb.image_eq
  have hV : IsCompactOpenIso p V := ⟨hp, hc, hb.injOn, by rw [he]; exact V.isOpen⟩
  have mass (hν : ν.IsHaarMeasure) {W : OpenSubgroup G} (hw : W ≤ V.comap f hf) :
      ν (f '' (W : Set G)) = ν ((p.comp f) '' (W : Set G)) := by
    have hself : MatchesHaar p ν ν := ⟨hν, hν, V, hV, by rw [he]⟩
    have hmapped : MapsTo f (W : Set G) (V : Set H) := hw
    rw [MonoidHom.coe_comp, image_comp]
    exact hself.image_eq hV hmapped.image_subset
  constructor
  · intro h
    obtain ⟨W, hw, hW, hmass⟩ := h.exists_subgroup_le (V.comap f hf)
    have hmapped : MapsTo f (W : Set G) (V : Set H) := hw
    refine ⟨h.1, h.2.1, W, ⟨hp.comp hf, hW.2.1, hV.2.2.1.comp hW.2.2.1 hmapped, ?_⟩,
      hmass.trans (mass h.2.1 hw)⟩
    change IsOpen ((p ∘ f) '' (W : Set G))
    rw [image_comp]
    exact hV.isOpen_image hW.2.2.2 hmapped.image_subset
  · intro h
    obtain ⟨W, hw, hW, hmass⟩ := h.exists_subgroup_le (V.comap f hf)
    have hmapped : MapsTo f (W : Set G) (V : Set H) := hw
    have hinj : InjOn (p ∘ f) (W : Set G) := hW.2.2.1
    refine ⟨h.1, h.2.1, W, ⟨hf, hW.2.1, hinj.of_comp, ?_⟩, hmass.trans (mass h.2.1 hw).symm⟩
    have ho : IsOpen ((p ∘ f) '' (W : Set G)) := hW.2.2.2
    rw [image_comp] at ho
    rw [← hV.2.2.1.preimage_image_inter hmapped.image_subset]
    exact (ho.preimage hp).inter V.isOpen

/-- The common power relation identifies the two Haar matching conditions. -/
theorem haarPower {G : Type u} {H : Type v} [Group G] [CommGroup H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] [LocallyCompactSpace G] [LocallyCompactSpace H]
    [SecondCountableTopology G] [SecondCountableTopology H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f g : G →* H) (m n : ℕ) : HaarPowerStatement f g m n := by
  intro hf hg hm hn he μ ν
  have eq : (powMonoidHom m).comp f = (powMonoidHom n).comp g := MonoidHom.ext he
  rw [hm.matchesHaar_iff hf, hn.matchesHaar_iff hg, eq]

end Langlands.Ngo.Nonstandard
