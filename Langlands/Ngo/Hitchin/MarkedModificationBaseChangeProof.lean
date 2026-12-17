import Langlands.Ngo.Hitchin.MarkedModificationBaseChange

/-! # Base change of the marked modification square -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

variable {Z S S' : Scheme.{u}} {z : Z ⟶ S}

/-- A cartesian section over a closed mark gives excision over its reduction. -/
private theorem excisionOfCartesian {U D : Scheme.{u}} [IsClosedImmersion z]
    (i : U ⟶ S) [IsOpenImmersion i] (hc : Set.range i = (Set.range z)ᶜ)
    {p : D ⟶ S} {d : Z ⟶ D} (hd : IsPullback d (𝟙 Z) p z) :
    IsIso (pullback.snd p (Scheme.IdealSheafData.vanishingIdeal i.opensRange.compl).subschemeι) := by
  let I := Scheme.IdealSheafData.vanishingIdeal i.opensRange.compl
  have hle : z.ker ≤ I.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    change (Set.range i)ᶜ ⊆ (z.ker.support : Set S)
    rw [hc, compl_compl]
    exact z.range_subset_ker_support
  have hp := (IsPullback.of_id_snd (f := IsClosedImmersion.lift z I.subschemeι hle)).paste_horiz hd
  rw [IsClosedImmersion.lift_fac] at hp
  rw [← hp.isoPullback_inv_snd]
  infer_instance

/-- The two maps of the pulled-back overlap still exhibit a fibre product. -/
private theorem modificationOverlap (Q : ModificationSquare S) (f : S' ⟶ S) :
    IsPullback ((Over.pullback f).map Q.i).left ((Over.pullback f).map Q.j).left
      ((Over.pullback f).obj Q.U).hom ((Over.pullback f).obj Q.D).hom := by
  refine Q.overlap.paste_twist_right (IsPullback.of_hasPullback Q.U.hom f)
    (pullback.fst Q.D.hom f) (pullback.snd Q.D.hom f) pullback.condition _ _
    (family_isPullback (Over.mk f) Q.j).flip (family_isPullback (Over.mk f) Q.i).w ?_
  exact (Over.w ((Over.pullback f).map Q.i)).trans (Over.w ((Over.pullback f).map Q.j)).symm

/-- A change of test scheme pulls back the whole marking, including its
scheme-theoretic equation and overlap unit. -/
theorem markedModificationBaseChange : MarkedModificationBaseChangeStatement.{u} := by
  intro Z S Z' S' z hz z' b f hb Q M
  have : IsClosedImmersion z' := MorphismProperty.of_isPullback hb hz
  have hc : Set.range (pullback.snd Q.U.hom f) = (Set.range z')ᶜ := by
    have hr : Set.range z' = f ⁻¹' Set.range z := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback hb Set.univ
    rw [Scheme.Pullback.range_snd, M.complement, hr, Set.preimage_compl]
  have hw : M.d ≫ Q.D.hom = z := M.cartesian.w.trans (Category.id_comp _)
  let d' := pullback.lift (b ≫ M.d) z' (by rw [Category.assoc, hw, hb.w])
  have hd₁ : d' ≫ pullback.fst Q.D.hom f = b ≫ M.d := pullback.lift_fst _ _ _
  have hd₂ : d' ≫ pullback.snd Q.D.hom f = z' := pullback.lift_snd _ _ _
  have hd : IsPullback d' (𝟙 Z') (pullback.snd Q.D.hom f) z' :=
    M.cartesian.paste_twist_right (.of_hasPullback _ _) b z' hb.w b (𝟙 Z')
      .of_id_snd hd₁ (hd₂.trans (Category.id_comp _).symm)
  have h : Q.PullbackConditions f :=
    ⟨inferInstanceAs (IsOpenImmersion (pullback.snd Q.U.hom f)),
     inferInstanceAs (Etale (pullback.snd Q.D.hom f)), modificationOverlap Q f,
     excisionOfCartesian _ hc hd⟩
  refine ⟨h, ⟨hc, d', hd, (pullback.fst Q.D.hom f).appTop M.t, ?_,
    Units.map (pullback.fst Q.K.hom f).appTop.hom.toMonoidHom M.u, ?_⟩, hd₁, rfl, rfl⟩
  · have hs : IsPullback b d' M.d (pullback.fst Q.D.hom f) := by
      refine IsPullback.of_bot ?_ hd₁.symm (.of_hasPullback _ _)
      rw [hd₂, hw]
      exact hb
    change ∀ (Y : Scheme.{u}) (g : Y ⟶ pullback Q.D.hom f),
      (g ≫ pullback.fst Q.D.hom f).appTop M.t = 0 ↔ ∃ l : Y ⟶ Z', l ≫ d' = g
    intro Y g
    rw [M.equation]
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨hs.lift l g hl, hs.lift_snd _ _ _⟩
    · rintro ⟨l, rfl⟩
      exact ⟨l ≫ b, by rw [Category.assoc, hs.w, Category.assoc]⟩
  · change (pullback.fst Q.K.hom f).appTop (M.u : Γ(Q.K.left, ⊤)) =
      ((Over.pullback f).map Q.j).left.appTop ((pullback.fst Q.D.hom f).appTop M.t)
    have hj : ((Over.pullback f).map Q.j).left ≫ pullback.fst Q.D.hom f =
        pullback.fst Q.K.hom f ≫ Q.j.left := (family_isPullback (Over.mk f) Q.j).w
    rw [M.unit_eq, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hj]

end Langlands.Ngo.Hitchin
