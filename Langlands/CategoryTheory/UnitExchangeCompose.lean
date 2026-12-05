import Langlands.CategoryTheory.DerivedUnitConeExchange

/-!
# Composition of exchanges of units between three adjunctions
-/

noncomputable section

open CategoryTheory

namespace Langlands.DerivedCone

section Mate

variable {𝒜₀ 𝒢₀ 𝒜₁ 𝒢₁ 𝒜₂ 𝒢₂ : Type*} [Category* 𝒜₀] [Category* 𝒢₀] [Category* 𝒜₁]
  [Category* 𝒢₁] [Category* 𝒜₂] [Category* 𝒢₂]
  {j₀ : 𝒜₀ ⥤ 𝒢₀} {r₀ : 𝒢₀ ⥤ 𝒜₀} (adj₀ : j₀ ⊣ r₀)
  {j₁ : 𝒜₁ ⥤ 𝒢₁} {r₁ : 𝒢₁ ⥤ 𝒜₁} (adj₁ : j₁ ⊣ r₁)
  {j₂ : 𝒜₂ ⥤ 𝒢₂} {r₂ : 𝒢₂ ⥤ 𝒜₂} (adj₂ : j₂ ⊣ r₂)
  {t₂ : 𝒜₀ ⥤ 𝒜₁} {t₁ : 𝒜₁ ⥤ 𝒜₂} {t₃ : 𝒜₀ ⥤ 𝒜₂}
  {g₂ : 𝒢₀ ⥤ 𝒢₁} {g₁ : 𝒢₁ ⥤ 𝒢₂} {g₃ : 𝒢₀ ⥤ 𝒢₂}
  (c₁ : t₁ ⋙ j₂ ⟶ j₁ ⋙ g₁) (c₂ : t₂ ⋙ j₁ ⟶ j₀ ⋙ g₂) (c₃ : t₃ ⋙ j₂ ⟶ j₀ ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

/-- The mate of a pasted square is the pasting of the mates, for squares between three
adjunctions: if `c₃` is the pasting of `c₂` and `c₁` up to `ut` and `ug`, then so are their
mates. -/
theorem mateEquiv_app_paste₃
    (hc : ∀ M, c₃.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.app (t₂.obj M) ≫ g₁.map (c₂.app M)) (N : 𝒢₀) :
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
      c₁.app (t₂.obj (r₀.obj N)) ≫ g₁.map (j₁.map x) :=
    c₁.naturality x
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

end Mate

section Paste

variable {𝒜₀ 𝒢₀ 𝒮₀ 𝒜₁ 𝒢₁ 𝒮₁ 𝒜₂ 𝒢₂ 𝒮₂ : Type*} [Category* 𝒜₀] [Category* 𝒢₀] [Category* 𝒮₀]
  [Category* 𝒜₁] [Category* 𝒢₁] [Category* 𝒮₁] [Category* 𝒜₂] [Category* 𝒢₂] [Category* 𝒮₂]
  {i₀ : 𝒜₀ ⥤ 𝒮₀} {j₀ : 𝒜₀ ⥤ 𝒢₀} {r₀ : 𝒢₀ ⥤ 𝒜₀} (adj₀ : j₀ ⊣ r₀)
  {i₁ : 𝒜₁ ⥤ 𝒮₁} {j₁ : 𝒜₁ ⥤ 𝒢₁} {r₁ : 𝒢₁ ⥤ 𝒜₁} (adj₁ : j₁ ⊣ r₁)
  {i₂ : 𝒜₂ ⥤ 𝒮₂} {j₂ : 𝒜₂ ⥤ 𝒢₂} {r₂ : 𝒢₂ ⥤ 𝒜₂} (adj₂ : j₂ ⊣ r₂)
  {t₂ : 𝒜₀ ⥤ 𝒜₁} {t₁ : 𝒜₁ ⥤ 𝒜₂} {t₃ : 𝒜₀ ⥤ 𝒜₂}
  {s₂ : 𝒮₀ ⥤ 𝒮₁} {s₁ : 𝒮₁ ⥤ 𝒮₂} {s₃ : 𝒮₀ ⥤ 𝒮₂}
  {g₂ : 𝒢₀ ⥤ 𝒢₁} {g₁ : 𝒢₁ ⥤ 𝒢₂} {g₃ : 𝒢₀ ⥤ 𝒢₂}
  (a₁ : i₁ ⋙ s₁ ⟶ t₁ ⋙ i₂) (a₂ : i₀ ⋙ s₂ ⟶ t₂ ⋙ i₁) (a₃ : i₀ ⋙ s₃ ⟶ t₃ ⋙ i₂)
  (c₁ : t₁ ⋙ j₂ ≅ j₁ ⋙ g₁) (c₂ : t₂ ⋙ j₁ ≅ j₀ ⋙ g₂) (c₃ : t₃ ⋙ j₂ ≅ j₀ ⋙ g₃)
  (ut : t₃ ⟶ t₂ ⋙ t₁) (us : s₃ ⟶ s₂ ⋙ s₁) (ug : g₃ ⟶ g₂ ⋙ g₁)

private lemma inv_paste₃
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : 𝒜₀) :
    c₃.inv.app M ≫ j₂.map (ut.app M) =
      ug.app (j₀.obj M) ≫ g₁.map (c₂.inv.app M) ≫ c₁.inv.app (t₂.obj M) := by
  rw [← cancel_epi (c₃.hom.app M), Iso.hom_inv_id_app_assoc, reassoc_of% (hc M)]
  have h₂ : g₁.map (c₂.hom.app M) ≫ g₁.map (c₂.inv.app M) = 𝟙 _ := by
    rw [← g₁.map_comp, Iso.hom_inv_id_app, g₁.map_id]
  rw [reassoc_of% h₂, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- **Composition of the exchanges of the targets of the units** between three adjunctions: if
the comparisons `a` of the first functors and `c` of the restrictions paste, through `ut`, `us`
and `ug`, then so do the exchanges `unitExchangeSnd`. -/
theorem unitExchangeSnd_paste₃
    (ha : ∀ M, a₃.app M ≫ i₂.map (ut.app M) =
      us.app (i₀.obj M) ≫ s₁.map (a₂.app M) ≫ a₁.app (t₂.obj M))
    (hc : ∀ M, c₃.hom.app M ≫ ug.app (j₀.obj M) =
      j₂.map (ut.app M) ≫ c₁.hom.app (t₂.obj M) ≫ g₁.map (c₂.hom.app M)) (M : 𝒜₀) :
    (unitExchangeSnd adj₀ adj₂ a₃ c₃).app M ≫ ((j₂ ⋙ r₂) ⋙ i₂).map (ut.app M) =
      us.app (((j₀ ⋙ r₀) ⋙ i₀).obj M) ≫ s₁.map ((unitExchangeSnd adj₀ adj₁ a₂ c₂).app M) ≫
        (unitExchangeSnd adj₁ adj₂ a₁ c₁).app (t₂.obj M) := by
  rw [unitExchangeSnd_app, unitExchangeSnd_app, unitExchangeSnd_app]
  set y := (mateEquiv adj₀ adj₁ c₂.hom).app (j₀.obj M) ≫ r₁.map (c₂.inv.app M) with hy
  set z := (mateEquiv adj₁ adj₂ c₁.hom).app (j₁.obj (t₂.obj M)) ≫
    r₂.map (c₁.inv.app (t₂.obj M)) with hz
  have hp := mateEquiv_app_paste₃ adj₀ adj₁ adj₂ c₁.hom c₂.hom c₃.hom ut ug hc (j₀.obj M)
  have hn := (mateEquiv adj₁ adj₂ c₁.hom).naturality (c₂.inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hinner : (mateEquiv adj₀ adj₂ c₃.hom).app (j₀.obj M) ≫ r₂.map (c₃.inv.app M) ≫
      r₂.map (j₂.map (ut.app M)) = ut.app (r₀.obj (j₀.obj M)) ≫ t₁.map y ≫ z := by
    rw [← r₂.map_comp, inv_paste₃ c₁ c₂ c₃ ut ug hc M, r₂.map_comp, reassoc_of% hp, r₂.map_comp,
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

end Paste

end Langlands.DerivedCone
