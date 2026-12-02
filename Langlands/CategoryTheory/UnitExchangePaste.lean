import Langlands.CategoryTheory.DerivedUnitConeExchange

/-!
# Pasting of exchanges of units
-/

noncomputable section

open CategoryTheory

namespace Langlands.DerivedCone

section Mate

variable {𝒜 𝒢 : Type*} [Category* 𝒜] [Category* 𝒢] {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} (adj : j ⊣ r)
  {t₁ t₂ t₃ : 𝒜 ⥤ 𝒜} {g₁ g₂ g₃ : 𝒢 ⥤ 𝒢}
  (c₁ : t₁ ⋙ j ⟶ j ⋙ g₁) (c₂ : t₂ ⋙ j ⟶ j ⋙ g₂) (c₃ : t₃ ⋙ j ⟶ j ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

/-- The mate of a pasted square is the pasting of the mates: if `c₃` is the pasting of `c₂` and
`c₁` up to `ut` and `ug`, then so are their mates along `j ⊣ r`. -/
theorem mateEquiv_app_paste
    (hc : ∀ M, c₃.app M ≫ ug.app (j.obj M) =
      j.map (ut.app M) ≫ c₁.app (t₂.obj M) ≫ g₁.map (c₂.app M)) (N : 𝒢) :
    (mateEquiv adj adj c₃).app N ≫ r.map (ug.app N) =
      ut.app (r.obj N) ≫ t₁.map ((mateEquiv adj adj c₂).app N) ≫
        (mateEquiv adj adj c₁).app (g₂.obj N) := by
  rw [mateEquiv_app_eq, mateEquiv_app_eq, mateEquiv_app_eq]
  simp only [Category.assoc]
  have hu : g₃.map (adj.counit.app N) ≫ ug.app N =
      ug.app (j.obj (r.obj N)) ≫ g₁.map (g₂.map (adj.counit.app N)) :=
    ug.naturality (adj.counit.app N)
  have hη : ut.app (r.obj N) ≫ adj.unit.app (t₁.obj (t₂.obj (r.obj N))) =
      adj.unit.app (t₃.obj (r.obj N)) ≫ r.map (j.map (ut.app (r.obj N))) :=
    adj.unit.naturality (ut.app (r.obj N))
  set x := adj.unit.app (t₂.obj (r.obj N)) ≫ r.map (c₂.app (r.obj N)) ≫
    r.map (g₂.map (adj.counit.app N)) with hx
  have hη₁ : t₁.map x ≫ adj.unit.app (t₁.obj (r.obj (g₂.obj N))) =
      adj.unit.app (t₁.obj (t₂.obj (r.obj N))) ≫ r.map (j.map (t₁.map x)) :=
    adj.unit.naturality (t₁.map x)
  have hc₁ : j.map (t₁.map x) ≫ c₁.app (r.obj (g₂.obj N)) =
      c₁.app (t₂.obj (r.obj N)) ≫ g₁.map (j.map x) :=
    c₁.naturality x
  have hjx : j.map x ≫ adj.counit.app (g₂.obj N) =
      c₂.app (r.obj N) ≫ g₂.map (adj.counit.app N) := by
    rw [hx]
    simp
  rw [reassoc_of% hη₁, reassoc_of% hη]
  congr 1
  simp only [← r.map_comp]
  congr 1
  rw [hu, reassoc_of% (hc (r.obj N)), reassoc_of% hc₁, ← Functor.map_comp g₁ (j.map x), hjx,
    Functor.map_comp]

end Mate

section Paste

variable {𝒜 𝒢 𝒮 : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮]
  {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} (adj : j ⊣ r)
  {t₁ t₂ t₃ : 𝒜 ⥤ 𝒜} {s₁ s₂ s₃ : 𝒮 ⥤ 𝒮} {g₁ g₂ g₃ : 𝒢 ⥤ 𝒢}
  (a₁ : i ⋙ s₁ ⟶ t₁ ⋙ i) (a₂ : i ⋙ s₂ ⟶ t₂ ⋙ i) (a₃ : i ⋙ s₃ ⟶ t₃ ⋙ i)
  (c₁ : t₁ ⋙ j ≅ j ⋙ g₁) (c₂ : t₂ ⋙ j ≅ j ⋙ g₂) (c₃ : t₃ ⋙ j ≅ j ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (us : s₃ ⟶ s₂ ⋙ s₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

private lemma inv_paste
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j.obj M) =
      j.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : 𝒜) :
    c₃.inv.app M ≫ j.map (ut.app M) =
      ug.app (j.obj M) ≫ g₁.map (c₂.inv.app M) ≫ c₁.inv.app (t₂.obj M) := by
  rw [← cancel_epi (c₃.hom.app M), Iso.hom_inv_id_app_assoc, reassoc_of% (hc M)]
  have h₂ : g₁.map (c₂.hom.app M) ≫ g₁.map (c₂.inv.app M) = 𝟙 _ := by
    rw [← g₁.map_comp, Iso.hom_inv_id_app, g₁.map_id]
  rw [reassoc_of% h₂, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- **Pasting of the exchanges of the targets of the units**: if the comparisons `a` of the
first functors and `c` of the pullbacks paste, through `ut`, `us` and `ug`, then so do the
exchanges `unitExchangeSnd`. -/
theorem unitExchangeSnd_paste
    (ha : ∀ M, a₃.app M ≫ i.map (ut.app M) =
      us.app (i.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j.obj M) =
      j.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : 𝒜) :
    (unitExchangeSnd adj adj a₃ c₃).app M ≫ ((j ⋙ r) ⋙ i).map (ut.app M) =
      us.app (((j ⋙ r) ⋙ i).obj M) ≫ s₁.map ((unitExchangeSnd adj adj a₂ c₂).app M) ≫
        (unitExchangeSnd adj adj a₁ c₁).app (t₂.obj M) := by
  rw [unitExchangeSnd_app, unitExchangeSnd_app, unitExchangeSnd_app]
  set y := (mateEquiv adj adj c₂.hom).app (j.obj M) ≫ r.map (c₂.inv.app M) with hy
  set z := (mateEquiv adj adj c₁.hom).app (j.obj (t₂.obj M)) ≫ r.map (c₁.inv.app (t₂.obj M))
    with hz
  have hp := mateEquiv_app_paste adj c₁.hom c₂.hom c₃.hom ut ug hc (j.obj M)
  have hn := (mateEquiv adj adj c₁.hom).naturality (c₂.inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hinner : (mateEquiv adj adj c₃.hom).app (j.obj M) ≫ r.map (c₃.inv.app M) ≫
      r.map (j.map (ut.app M)) = ut.app (r.obj (j.obj M)) ≫ t₁.map y ≫ z := by
    rw [← r.map_comp, inv_paste c₁ c₂ c₃ ut ug hc M, r.map_comp, reassoc_of% hp, r.map_comp,
      ← reassoc_of% hn, hy, hz, t₁.map_comp]
    simp only [Category.assoc]
  have hna := a₁.naturality y
  dsimp only [Functor.comp_map, Functor.comp_obj] at hna
  change (a₃.app (r.obj (j.obj M)) ≫ i.map ((mateEquiv adj adj c₃.hom).app (j.obj M) ≫
      r.map (c₃.inv.app M))) ≫ i.map (r.map (j.map (ut.app M))) = _
  rw [Category.assoc, ← i.map_comp, Category.assoc, hinner, i.map_comp, i.map_comp,
    reassoc_of% (ha _), s₁.map_comp, ← reassoc_of% hna]
  simp only [Category.assoc]
  rfl

end Paste

end Langlands.DerivedCone
