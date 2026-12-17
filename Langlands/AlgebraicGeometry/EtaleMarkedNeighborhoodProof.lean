import Langlands.AlgebraicGeometry.EtaleMarkedNeighborhood
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Shrinking an étale morphism along a prescribed lift -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

private theorem isIso_snd_of_identity {S Z V : Scheme.{u}} {z : Z ⟶ S} {f : V ⟶ S}
    {t : Z ⟶ V} (h : IsPullback t (𝟙 Z) f z) : IsIso (pullback.snd f z) := by
  rw [← h.isoPullback_inv_snd]
  infer_instance

/-- Removing all other lifts leaves exactly the chosen section over the closed subscheme. -/
theorem etaleMarkedNeighborhood : EtaleMarkedNeighborhoodStatement.{u} := by
  intro S Z E z _ e _ a ha
  let p := pullback.fst e z
  let q := pullback.snd e z
  let s : Z ⟶ pullback e z := pullback.lift a (𝟙 Z) (by simpa using ha)
  have hsp : s ≫ p = a := pullback.lift_fst _ _ _
  have hsq : s ≫ q = 𝟙 Z := pullback.lift_snd _ _ _
  -- The diagonal of an étale map is open, so we can cancel q on the right.
  have hs : IsOpenImmersion s := by
    let : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale :=
      MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
        fun _ _ _ _ ↦ inferInstanceAs (IsOpenImmersion _)
    apply MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) s q inferInstance
    rw [hsq]
    infer_instance
  let V : E.Opens := ⟨(p '' (Set.range s)ᶜ)ᶜ,
    (p.isClosedEmbedding.isClosedMap _ s.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩
  have hV (x : E) : x ∈ V ↔ e x ∉ Set.range z ∨ x ∈ Set.range a := by
    change x ∉ p '' (Set.range s)ᶜ ↔ _
    have hr : p '' Set.range s = Set.range a := by
      rw [← Set.range_comp, ← hsp]
      rfl
    rw [Set.image_compl_eq_range_sdiff_image p.isClosedEmbedding.injective, hr,
      show Set.range p = e ⁻¹' Set.range z from Scheme.Pullback.range_fst e z,
      Set.mem_sdiff, Set.mem_preimage]
    tauto
  have haV : Set.range a ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx ↦ (hV x).mpr (.inr hx)
  let t := IsOpenImmersion.lift V.ι a haV
  have ht : t ≫ V.ι = a := IsOpenImmersion.lift_fac _ _ _
  -- The inverse image of V under p is exactly the open subscheme given by s.
  have htop : IsPullback t s V.ι p := by
    apply IsOpenImmersion.isPullback _ _ _ _ (hsp.trans ht.symm)
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange,
      Scheme.Opens.range_ι]
    change p ⁻¹' (p '' (Set.range s)ᶜ)ᶜ = Set.range s
    rw [Set.preimage_compl, Set.preimage_image_eq _ p.isClosedEmbedding.injective, compl_compl]
  have hpb : IsPullback t (𝟙 Z) (V.ι ≫ e) z := by
    rw [← hsq]
    exact htop.paste_vert (IsPullback.of_hasPullback e z)
  refine ⟨V, t, hV, ht, inferInstance, hpb, isIso_snd_of_identity hpb, ?_⟩
  intro U u _ hu
  -- Factor the reduced complement through Z using its vanishing ideal.
  let I := Scheme.IdealSheafData.vanishingIdeal u.opensRange.compl
  have hle : z.ker ≤ I.subschemeι.ker := by
    rw [I.ker_subschemeι]
    apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    change (Set.range u)ᶜ ⊆ (z.ker.support : Set S)
    rw [hu, compl_compl, Scheme.Hom.support_ker]
    exact subset_closure
  let r := IsClosedImmersion.lift z I.subschemeι hle
  have hr : r ≫ z = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  change IsIso (pullback.snd (V.ι ≫ e) I.subschemeι)
  rw [← hr]
  exact isIso_snd_of_identity ((IsPullback.of_id_snd (f := r)).paste_horiz hpb)

end Langlands.AlgebraicGeometry
