import Langlands.CategoryTheory.UnitExchangePaste
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Pasting of exchanges between different specialization units
-/

open CategoryTheory CategoryTheory.TwoSquare

namespace Langlands.DerivedCone

section Mates

variable {A₀ A₁ A₂ G₀ G₁ G₂ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂] [Category* G₀] [Category* G₁] [Category* G₂]
  {j₀ : A₀ ⥤ G₀} {r₀ : G₀ ⥤ A₀} {j₁ : A₁ ⥤ G₁} {r₁ : G₁ ⥤ A₁}
  {j₂ : A₂ ⥤ G₂} {r₂ : G₂ ⥤ A₂} (adj₀ : j₀ ⊣ r₀) (adj₁ : j₁ ⊣ r₁) (adj₂ : j₂ ⊣ r₂)
  {t₂ : A₀ ⥤ A₁} {t₁ : A₁ ⥤ A₂} {t₃ : A₀ ⥤ A₂}
  {g₂ : G₀ ⥤ G₁} {g₁ : G₁ ⥤ G₂} {g₃ : G₀ ⥤ G₂}
  (c₁ : t₁ ⋙ j₂ ⟶ j₁ ⋙ g₁) (c₂ : t₂ ⋙ j₁ ⟶ j₀ ⋙ g₂) (c₃ : t₃ ⋙ j₂ ⟶ j₀ ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

/-- Pasting of mates for three adjunctions, allowing comparison maps with the two composite
functors. -/
theorem mateEquiv_app_paste_along
    (hc : ∀ M, c₃.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.app (t₂.obj M) ≫ g₁.map (c₂.app M)) (N : G₀) :
    (mateEquiv adj₀ adj₂ c₃).app N ≫ r₂.map (ug.app N) =
      ut.app (r₀.obj N) ≫ t₁.map ((mateEquiv adj₀ adj₁ c₂).app N) ≫
        (mateEquiv adj₁ adj₂ c₁).app (g₂.obj N) := by
  rw [mateEquiv_app_eq, mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [Category.assoc]
  have hu : g₃.map (adj₀.counit.app N) ≫ ug.app N =
      ug.app (j₀.obj (r₀.obj N)) ≫ g₁.map (g₂.map (adj₀.counit.app N)) :=
    ug.naturality (adj₀.counit.app N)
  have hη : ut.app (r₀.obj N) ≫ adj₂.unit.app (t₁.obj (t₂.obj (r₀.obj N))) =
      adj₂.unit.app (t₃.obj (r₀.obj N)) ≫ r₂.map (j₂.map (ut.app (r₀.obj N))) :=
    adj₂.unit.naturality (ut.app (r₀.obj N))
  set x := adj₁.unit.app (t₂.obj (r₀.obj N)) ≫ r₁.map (c₂.app (r₀.obj N)) ≫
    r₁.map (g₂.map (adj₀.counit.app N)) with hx
  have hη₁ : t₁.map x ≫ adj₂.unit.app (t₁.obj (r₁.obj (g₂.obj N))) =
      adj₂.unit.app (t₁.obj (t₂.obj (r₀.obj N))) ≫ r₂.map (j₂.map (t₁.map x)) :=
    adj₂.unit.naturality (t₁.map x)
  have hc₁ : j₂.map (t₁.map x) ≫ c₁.app (r₁.obj (g₂.obj N)) =
      c₁.app (t₂.obj (r₀.obj N)) ≫ g₁.map (j₁.map x) := c₁.naturality x
  have hjx : j₁.map x ≫ adj₁.counit.app (g₂.obj N) =
      c₂.app (r₀.obj N) ≫ g₂.map (adj₀.counit.app N) := by
    rw [hx]
    simp
  rw [reassoc_of% hη₁, reassoc_of% hη]
  congr 1
  simp only [← r₂.map_comp]
  congr 1
  rw [hu, reassoc_of% (hc (r₀.obj N)), reassoc_of% hc₁, ← Functor.map_comp g₁ (j₁.map x), hjx,
    Functor.map_comp]

/-- If the pasted mates agree, their left adjoint squares paste through the same comparison
maps. -/
theorem mateEquiv_app_paste_along_converse
    (h : ∀ N, (mateEquiv adj₀ adj₂ c₃).app N ≫ r₂.map (ug.app N) =
      ut.app (r₀.obj N) ≫ t₁.map ((mateEquiv adj₀ adj₁ c₂).app N) ≫
        (mateEquiv adj₁ adj₂ c₁).app (g₂.obj N)) (M : A₀) :
    c₃.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.app (t₂.obj M) ≫ g₁.map (c₂.app M) := by
  have he : TwoSquare.whiskerBottom c₃ ug = (c₂ ≫ₕ c₁).whiskerTop ut := by
    apply (mateEquiv adj₀ adj₂).injective
    rw [mateEquiv_whiskerBottom]
    have he := mateEquiv_whiskerTop_whiskerBottom adj₀ adj₂ (c₂ ≫ₕ c₁) ut (𝟙 (g₂ ⋙ g₁))
    have h₀ : ((c₂ ≫ₕ c₁).whiskerTop ut).whiskerBottom (𝟙 (g₂ ⋙ g₁)) =
        (c₂ ≫ₕ c₁).whiskerTop ut := by
      ext Z
      simp [TwoSquare.whiskerBottom]
    have h₁ : (((mateEquiv adj₀ adj₂) (c₂ ≫ₕ c₁)).whiskerRight ut).whiskerLeft (𝟙 (g₂ ⋙ g₁)) =
        ((mateEquiv adj₀ adj₂) (c₂ ≫ₕ c₁)).whiskerRight ut := by
      ext Z
      simp [TwoSquare.whiskerLeft]
    rw [h₀, h₁] at he
    rw [he, mateEquiv_vcomp adj₀ adj₁ adj₂]
    ext N
    simpa [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.vComp, Category.assoc] using h N
  have hm := NatTrans.congr_app he M
  simpa [TwoSquare.whiskerBottom, TwoSquare.whiskerTop, TwoSquare.hComp, Category.assoc] using hm

end Mates

section Units

variable {A₀ A₁ A₂ G₀ G₁ G₂ S₀ S₁ S₂ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂] [Category* G₀] [Category* G₁] [Category* G₂]
  [Category* S₀] [Category* S₁] [Category* S₂]
  {j₀ : A₀ ⥤ G₀} {r₀ : G₀ ⥤ A₀} {j₁ : A₁ ⥤ G₁} {r₁ : G₁ ⥤ A₁}
  {j₂ : A₂ ⥤ G₂} {r₂ : G₂ ⥤ A₂} (adj₀ : j₀ ⊣ r₀) (adj₁ : j₁ ⊣ r₁) (adj₂ : j₂ ⊣ r₂)
  {i₀ : A₀ ⥤ S₀} {i₁ : A₁ ⥤ S₁} {i₂ : A₂ ⥤ S₂}
  {t₂ : A₀ ⥤ A₁} {t₁ : A₁ ⥤ A₂} {t₃ : A₀ ⥤ A₂}
  {g₂ : G₀ ⥤ G₁} {g₁ : G₁ ⥤ G₂} {g₃ : G₀ ⥤ G₂}
  {s₂ : S₀ ⥤ S₁} {s₁ : S₁ ⥤ S₂} {s₃ : S₀ ⥤ S₂}
  (a₁ : i₁ ⋙ s₁ ⟶ t₁ ⋙ i₂) (a₂ : i₀ ⋙ s₂ ⟶ t₂ ⋙ i₁) (a₃ : i₀ ⋙ s₃ ⟶ t₃ ⋙ i₂)
  (c₁ : t₁ ⋙ j₂ ≅ j₁ ⋙ g₁) (c₂ : t₂ ⋙ j₁ ≅ j₀ ⋙ g₂) (c₃ : t₃ ⋙ j₂ ≅ j₀ ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (us : s₃ ⟶ s₂ ⋙ s₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

/-- The inverse isomorphisms in a pasting of pullback squares satisfy the reversed pasting law. -/
theorem unitExchange_inverse_paste
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : A₀) :
    c₃.inv.app M ≫ j₂.map (ut.app M) =
      ug.app (j₀.obj M) ≫ g₁.map (c₂.inv.app M) ≫ c₁.inv.app (t₂.obj M) := by
  rw [← cancel_epi (c₃.hom.app M), Iso.hom_inv_id_app_assoc, reassoc_of% (hc M)]
  have h : g₁.map (c₂.hom.app M) ≫ g₁.map (c₂.inv.app M) = 𝟙 _ := by
    rw [← g₁.map_comp, Iso.hom_inv_id_app, g₁.map_id]
  rw [reassoc_of% h, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Exchanges on the targets of the units paste through `ut`, `us` and `ug` when their
constituent squares of pullbacks do. -/
theorem unitExchangeSnd_paste_along
    (ha : ∀ M, a₃.app M ≫ i₂.map (ut.app M) =
      us.app (i₀.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : A₀) :
    (unitExchangeSnd adj₀ adj₂ a₃ c₃).app M ≫ ((j₂ ⋙ r₂) ⋙ i₂).map (ut.app M) =
      us.app (((j₀ ⋙ r₀) ⋙ i₀).obj M) ≫ s₁.map ((unitExchangeSnd adj₀ adj₁ a₂ c₂).app M) ≫
        (unitExchangeSnd adj₁ adj₂ a₁ c₁).app (t₂.obj M) := by
  rw [unitExchangeSnd_app, unitExchangeSnd_app, unitExchangeSnd_app]
  set y := (mateEquiv adj₀ adj₁ c₂.hom).app (j₀.obj M) ≫ r₁.map (c₂.inv.app M) with hy
  set z := (mateEquiv adj₁ adj₂ c₁.hom).app (j₁.obj (t₂.obj M)) ≫ r₂.map (c₁.inv.app (t₂.obj M))
    with hz
  have hp := mateEquiv_app_paste_along adj₀ adj₁ adj₂ c₁.hom c₂.hom c₃.hom ut ug hc (j₀.obj M)
  have hn := (mateEquiv adj₁ adj₂ c₁.hom).naturality (c₂.inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hinner : (mateEquiv adj₀ adj₂ c₃.hom).app (j₀.obj M) ≫ r₂.map (c₃.inv.app M) ≫
      r₂.map (j₂.map (ut.app M)) = ut.app (r₀.obj (j₀.obj M)) ≫ t₁.map y ≫ z := by
    rw [← r₂.map_comp, unitExchange_inverse_paste c₁ c₂ c₃ ut ug hc M, r₂.map_comp, reassoc_of% hp, r₂.map_comp,
      ← reassoc_of% hn, hy, hz, t₁.map_comp]
    simp only [Category.assoc]
  have hna := a₁.naturality y
  dsimp only [Functor.comp_map, Functor.comp_obj] at hna
  change (a₃.app (r₀.obj (j₀.obj M)) ≫ i₂.map ((mateEquiv adj₀ adj₂ c₃.hom).app (j₀.obj M) ≫
      r₂.map (c₃.inv.app M))) ≫ i₂.map (r₂.map (j₂.map (ut.app M))) = _
  rw [Category.assoc, ← i₂.map_comp, Category.assoc, hinner, i₂.map_comp, i₂.map_comp,
    reassoc_of% (ha _), s₁.map_comp, ← reassoc_of% hna]
  simp only [Category.assoc]
  rfl

end Units

end Langlands.DerivedCone
