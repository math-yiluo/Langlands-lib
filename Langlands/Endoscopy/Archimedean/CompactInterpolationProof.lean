import Langlands.Endoscopy.Archimedean.CompactInterpolation

/-! # Finite descent for uniform compact type bounds -/

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open scoped Classical

namespace Tests

variable (A : Tests) {s t : Finset A.Types}

theorem leftPart_mono (hst : s ⊆ t) : A.leftPart s ≤ A.leftPart t :=
  iSup_mono fun _ => iSup_mono' fun h => ⟨hst h, le_rfl⟩

theorem rightPart_mono (hst : s ⊆ t) : A.rightPart s ≤ A.rightPart t :=
  iSup_mono fun _ => iSup_mono' fun h => ⟨hst h, le_rfl⟩

end Tests

namespace Interpolation

variable {A : Tests} {D : Spectrum A.test} [PartialOrder D.Label] (P : Interpolation A D)

theorem mem_closure {s : Finset D.Label} {η : D.Label} :
    η ∈ P.closure s ↔ ∃ δ ∈ s, η ≤ δ := by
  simp only [closure, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_Iic]

theorem realize (s : Finset D.Label) (f : A.test) (hf : D.Supported s f) :
    ∃ g, A.bounded (P.bound s) g ∧ D.transform g = D.transform f := by
  suffices solve : ∀ t : Finset D.Label, t ⊆ P.closure s →
      (∀ δ ∈ t, ∀ η ≤ δ, η ∈ t) →
      ∀ u, D.Supported t u → ∃ g, A.bounded (P.bound s) g ∧ D.transform g = D.transform u by
    refine solve (P.closure s) (Finset.Subset.refl _) ?_ f ?_
    · intro δ hδ η hη
      obtain ⟨ζ, hζ, h⟩ := P.mem_closure.mp hδ
      exact P.mem_closure.mpr ⟨ζ, hζ, hη.trans h⟩
    · intro y hy
      exact hf y fun h => hy (P.mem_closure.mpr ⟨_, h, le_rfl⟩)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht down u hu
    by_cases ne : t.Nonempty
    · obtain ⟨δ, hδ, hmax⟩ := Finset.exists_maximal ne
      obtain ⟨h, hl, hr, eq⟩ := P.lift δ u
      have lower : ∀ ζ ∈ t.erase δ, ∀ η ≤ ζ, η ∈ t.erase δ := by
        intro ζ hζ η hη
        obtain ⟨hne, hζt⟩ := Finset.mem_erase.mp hζ
        refine Finset.mem_erase.mpr ⟨?_, down ζ hζt η hη⟩
        rintro rfl
        exact hne (le_antisymm (hmax hζt hη) hη)
      have hs : D.Supported (t.erase δ) (u - h) := by
        intro y hy
        rw [map_sub, Pi.sub_apply]
        by_cases he : D.label y = δ
        · exact sub_eq_zero.mpr (eq y he).symm
        have hout : D.label y ∉ t := fun hmem => hy (Finset.mem_erase.mpr ⟨he, hmem⟩)
        have hz : D.transform h y = 0 := by
          by_contra hn
          obtain ⟨τ, hτ, hm⟩ := P.detects _ h hl y hn
          exact hout (down δ hδ _ (P.below δ τ hτ _ hm))
        rw [hu y hout, hz, sub_zero]
      obtain ⟨g, hg, hge⟩ := ih _ (Finset.erase_ssubset hδ)
        (Finset.Subset.trans (Finset.erase_subset _ _) ht) lower (u - h) hs
      have incl : P.lowest δ ∪ P.right δ ⊆ P.bound s := fun _ hmem =>
        Finset.mem_biUnion.mpr ⟨δ, ht hδ, hmem⟩
      have hL : P.lowest δ ⊆ P.bound s := fun _ hτ => incl (Finset.mem_union_left _ hτ)
      have hR : P.right δ ⊆ P.bound s := fun _ hτ => incl (Finset.mem_union_right _ hτ)
      refine ⟨g + h, ⟨(A.leftPart _).add_mem hg.1 (A.leftPart_mono hL hl),
        (A.rightPart _).add_mem hg.2 (A.rightPart_mono hR hr)⟩, ?_⟩
      rw [map_add, hge, map_sub, sub_add_cancel]
    · refine ⟨0, ⟨(A.leftPart _).zero_mem, (A.rightPart _).zero_mem⟩, ?_⟩
      rw [map_zero]
      funext y
      exact (hu y fun h => ne ⟨_, h⟩).symm

include P in
theorem comparison : D.TypeComparison A.bounded := by
  constructor
  · intro Ω
    refine ⟨Ω.biUnion P.occurs, fun f hf y hy => ?_⟩
    by_contra hn
    exact hy (Finset.mem_biUnion.mpr (P.detects Ω f hf.1 y hn))
  · exact fun s => ⟨P.bound s, P.realize s⟩

end Interpolation

theorem SupportLink.comparison {A : Tests} {D S : Spectrum A.test} (H : SupportLink D S)
    (hD : D.TypeComparison A.bounded) : S.TypeComparison A.bounded := by
  constructor
  · intro Ω
    obtain ⟨s, hs⟩ := hD.1 Ω
    have finite : (⋃ δ ∈ (s : Set D.Label), {x | H.relates δ x}).Finite :=
      s.finite_toSet.biUnion fun δ _ => H.forward δ
    refine ⟨finite.toFinset, fun f hf x hx => ?_⟩
    by_contra h
    obtain ⟨y, hy, hn⟩ := H.readS f x h
    have hm : D.label y ∈ s := Classical.byContradiction fun hny => hn (hs f hf y hny)
    exact hx (finite.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨_, hm, hy⟩))
  · intro s
    have finite : (⋃ x ∈ (s : Set S.Label), {δ | H.relates δ x}).Finite :=
      s.finite_toSet.biUnion fun x _ => H.backward x
    obtain ⟨Ω, hΩ⟩ := hD.2 finite.toFinset
    refine ⟨Ω, fun f hf => ?_⟩
    have supp : D.Supported finite.toFinset f := by
      intro y hy
      by_contra h
      obtain ⟨x, hx, hn⟩ := H.readD f y h
      have hm : S.label x ∈ s := Classical.byContradiction fun hnx => hn (hf x hnx)
      exact hy (finite.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨_, hm, hx⟩))
    obtain ⟨g, hg, he⟩ := hΩ f supp
    refine ⟨g, hg, sub_eq_zero.mp ?_⟩
    rw [← map_sub]
    funext x
    change S.transform (g - f) x = 0
    by_contra hn
    obtain ⟨y, _, hy⟩ := H.readS _ x hn
    exact hy (by rw [map_sub, he, sub_self]; rfl)

theorem compactInterpolation : CompactInterpolationStatement := by
  refine ⟨fun _ _ _ P => ⟨P.realize, P.comparison, fun _ H => H.comparison P.comparison⟩, ?_⟩
  intro B S R q finite vanishes cuts hs
  constructor
  · intro Ω
    obtain ⟨s, h⟩ := hs.1 Ω
    have fin : (q ⁻¹' (s : Set S.Label)).Finite :=
      s.finite_toSet.preimage' fun x _ => finite x
    refine ⟨fin.toFinset, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ y hy
    apply vanishes
    intro x hx
    exact h f hf x fun m => hy (fin.mem_toFinset.mpr (show q (R.label y) ∈ s by rwa [← hx]))
  · intro t
    let s := t.image q
    obtain ⟨Ω, hΩ⟩ := hs.2 s
    refine ⟨Ω, fun u hu => ?_⟩
    obtain ⟨f, rfl⟩ := B.ker.mkQ_surjective u
    obtain ⟨g, keep, drop⟩ := cuts s f
    obtain ⟨h, hh, he⟩ := hΩ g drop
    refine ⟨B.ker.mkQ h, ⟨h, hh, rfl⟩, ?_⟩
    funext y
    by_cases hy : q (R.label y) ∈ s
    · have hz := vanishes (h - f) y fun x hx => by
        rw [map_sub, Pi.sub_apply, he, keep x (by rwa [hx]), sub_self]
      rw [map_sub, map_sub, Pi.sub_apply] at hz
      exact sub_eq_zero.mp hz
    · have hz := vanishes h y fun x hx => by rw [he, drop x (by rwa [hx])]
      exact hz.trans (hu y fun m => hy (Finset.mem_image_of_mem q m)).symm

end Langlands.Endoscopy.Archimedean.CompactTransfer
