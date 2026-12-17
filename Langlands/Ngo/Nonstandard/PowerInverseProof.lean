import Langlands.Ngo.Nonstandard.ProPPowerProof
import Langlands.Ngo.Nonstandard.HaarTransportProof

/-! # Local isomorphisms from homomorphisms inverse up to a power -/

open Langlands.Cohomology

namespace Langlands.Ngo.Nonstandard

universe u v

/-- A continuous endomorphism acting by a prime-to-p power is an isomorphism on
an open pro-p subgroup. -/
private lemma compactOpenIso_of_power {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {p n : ℕ} {U : OpenSubgroup G}
    (hU : IsProPSubgroup p U.toSubgroup) (hn : p.Coprime n)
    (e : G →* G) (he : Continuous e) (hp : ∀ x, e x = x ^ n) : IsCompactOpenIso e U := by
  have hb : Set.BijOn e (U : Set G) (U : Set G) := by
    rw [show ⇑e = (fun x => x ^ n) from funext hp]
    exact proPPower U.toSubgroup p n hU hn
  exact ⟨he, isCompact_iff_compactSpace.mpr hU.compactSpace, hb.injOn,
    by rw [hb.image_eq]; exact U.isOpen⟩

/-- The first composite gives injectivity and the other gives an open subgroup
inside the image. -/
private lemma compactOpenIso_of_composites {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {f : G →* H} {g : H →* G} {U : OpenSubgroup G} {V : OpenSubgroup H}
    (hf : Continuous f) (hg : Continuous g) (hU : IsCompactOpenIso (g.comp f) U)
    (hV : IsCompactOpenIso (f.comp g) V) : IsCompactOpenIso f U := by
  refine ⟨hf, hU.2.1, fun _ hx _ hy h => hU.2.2.1 hx hy (congrArg g h), ?_⟩
  let W := V ⊓ U.comap g hg
  have ho : IsOpen ((f.comp g) '' (W : Set H)) := hV.isOpen_image W.isOpen inf_le_left
  change IsOpen (U.toSubgroup.map f : Set H)
  apply Subgroup.isOpen_mono (H₁ := W.toSubgroup.map (f.comp g)) _ ho
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g y, hy.2, rfl⟩

/-- Both maps are local isomorphisms on the supplied open pro-p subgroups. -/
theorem powerInverse {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [T2Space H] (f : G →* H) (g : H →* G) (p n : ℕ) :
    PowerInverseStatement f g p n := by
  rintro ⟨U, hU⟩ ⟨V, hV⟩ hn hf hg hgf hfg
  have hu := compactOpenIso_of_power hU hn (g.comp f) (hg.comp hf) hgf
  have hv := compactOpenIso_of_power hV hn (f.comp g) (hf.comp hg) hfg
  exact ⟨⟨U, compactOpenIso_of_composites hf hg hu hv⟩,
    ⟨V, compactOpenIso_of_composites hg hf hv hu⟩⟩

end Langlands.Ngo.Nonstandard
