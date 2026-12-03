import Langlands.MathlibBase

/-!
# Formal coherence identities for transported actions

Formal identities in categories, used to compare actions transported along changes of
coefficients. A functor `T` (the change of coefficients) commutes, through natural
isomorphisms, with functors `Lτ`, `Lx`, `Ls`, … (pullbacks) and with their composition
isomorphisms; the identities below deduce, from such compatibilities, that `T` carries an action
`v ↦ c ≫ Lτ(v) ≫ t` built from these data to the corresponding action after the change of
coefficients.
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory

section Main

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] (T : C₁ ⥤ C₂) {Lτ₁ : C₁ ⥤ C₁}
  {Lτ₂ : C₂ ⥤ C₂} (d : Lτ₁ ⋙ T ≅ T ⋙ Lτ₂)

/-- If `ε ≫ T(c₀) ≫ d = c' ≫ Lτ₂(ε)` and `T(t₀) ≫ k = d ≫ Lτ₂(k) ≫ t'`, then the map
`v ↦ ε ≫ T(v) ≫ k` carries `v ↦ c₀ ≫ Lτ₁(v) ≫ t₀` to `w ↦ c' ≫ Lτ₂(w) ≫ t'`. -/
theorem transport_comp_map_comp {A' : C₂} {B Q₀ : C₁} {Q : C₂} (ε : A' ⟶ T.obj B)
    (k : T.obj Q₀ ⟶ Q) (c₀ : B ⟶ Lτ₁.obj B) (c' : A' ⟶ Lτ₂.obj A') (t₀ : Lτ₁.obj Q₀ ⟶ Q₀)
    (t' : Lτ₂.obj Q ⟶ Q) (v : B ⟶ Q₀)
    (h₁ : ε ≫ T.map c₀ ≫ d.hom.app B = c' ≫ Lτ₂.map ε)
    (h₂ : T.map t₀ ≫ k = d.hom.app Q₀ ≫ Lτ₂.map k ≫ t') :
    ε ≫ T.map (c₀ ≫ Lτ₁.map v ≫ t₀) ≫ k = c' ≫ Lτ₂.map (ε ≫ T.map v ≫ k) ≫ t' := by
  have hv : T.map (Lτ₁.map v) ≫ d.hom.app Q₀ = d.hom.app B ≫ Lτ₂.map (T.map v) :=
    d.hom.naturality v
  simp only [Functor.map_comp, Category.assoc, h₂]
  rw [reassoc_of% hv, reassoc_of% h₁]

end Main

section Unit

variable {E₁ E₂ C₁ C₂ : Type*} [Category E₁] [Category E₂] [Category C₁] [Category C₂]
  (T_Z : E₁ ⥤ E₂) (T : C₁ ⥤ C₂) {Lπ₁ : E₁ ⥤ C₁} {Lπ₂ : E₂ ⥤ C₂} {Lτ₁ : C₁ ⥤ C₁}
  {Lτ₂ : C₂ ⥤ C₂} (dπ : Lπ₁ ⋙ T ≅ T_Z ⋙ Lπ₂) (dτ : Lτ₁ ⋙ T ≅ T ⋙ Lτ₂)
  (c₁ : Lπ₁ ⟶ Lπ₁ ⋙ Lτ₁) (c₂ : Lπ₂ ⟶ Lπ₂ ⋙ Lτ₂)

/-- The first hypothesis of `transport_comp_map_comp` for `ε = Lπ₂(ω) ≫ dπ⁻¹`, from the
compatibility of `dπ`, `dτ` with the comparisons `c₁`, `c₂`. -/
theorem unit_comp_map_comp
    (hcoh : ∀ M, dπ.hom.app M ≫ c₂.app (T_Z.obj M) =
      T.map (c₁.app M) ≫ dτ.hom.app (Lπ₁.obj M) ≫ Lτ₂.map (dπ.hom.app M))
    {W : E₁} {W' : E₂} (ω : W' ⟶ T_Z.obj W) :
    (Lπ₂.map ω ≫ dπ.inv.app W) ≫ T.map (c₁.app W) ≫ dτ.hom.app (Lπ₁.obj W) =
      c₂.app W' ≫ Lτ₂.map (Lπ₂.map ω ≫ dπ.inv.app W) := by
  have h : T.map (c₁.app W) ≫ dτ.hom.app (Lπ₁.obj W) =
      dπ.hom.app W ≫ c₂.app (T_Z.obj W) ≫ Lτ₂.map (dπ.inv.app W) := by
    rw [reassoc_of% (hcoh W), ← Functor.map_comp, Iso.hom_inv_id_app]
    simp
  have hn : Lπ₂.map ω ≫ c₂.app (T_Z.obj W) = c₂.app W' ≫ Lτ₂.map (Lπ₂.map ω) :=
    c₂.naturality ω
  rw [Category.assoc, h, Iso.inv_hom_id_app_assoc, reassoc_of% hn, Functor.map_comp]

end Unit

section Transport

variable {S₁ S₂ C₁ C₂ : Type*} [Category S₁] [Category S₂] [Category C₁] [Category C₂]
  (T_S : S₁ ⥤ S₂) (T : C₁ ⥤ C₂) {Lx₁ : S₁ ⥤ C₁} {Lx₂ : S₂ ⥤ C₂} {Ls₁ : S₁ ⥤ S₁}
  {Ls₂ : S₂ ⥤ S₂} {Lτ₁ : C₁ ⥤ C₁} {Lτ₂ : C₂ ⥤ C₂} {Lτx₁ Lxs₁ : S₁ ⥤ C₁} {Lτx₂ Lxs₂ : S₂ ⥤ C₂}
  (cτx₁ : Lτx₁ ≅ Lx₁ ⋙ Lτ₁) (cxs₁ : Lxs₁ ≅ Ls₁ ⋙ Lx₁) (cτx₂ : Lτx₂ ≅ Lx₂ ⋙ Lτ₂)
  (cxs₂ : Lxs₂ ≅ Ls₂ ⋙ Lx₂)
  (dx : Lx₁ ⋙ T ≅ T_S ⋙ Lx₂) (ds : Ls₁ ⋙ T_S ≅ T_S ⋙ Ls₂) (dτ : Lτ₁ ⋙ T ≅ T ⋙ Lτ₂)
  (dτx : Lτx₁ ⋙ T ≅ T_S ⋙ Lτx₂) (dxs : Lxs₁ ⋙ T ≅ T_S ⋙ Lxs₂)

/-- The second hypothesis of `transport_comp_map_comp` for the transport
`t = cτx⁻¹ ≫ e ≫ cxs ≫ Lx(act)` of an action `act : Ls C ⟶ C`, from the compatibility of the
comparisons `d` with the composition isomorphisms `cτx`, `cxs` and with the identifications
`e : Lτx ⟶ Lxs`, and from the
compatibility `T_S(act₀) ≫ c = ds ≫ Ls₂(c) ≫ act` of `c : T_S C₀ ⟶ C` with the actions. -/
theorem transport_map_comp_eq
    (hτx : ∀ M, dτx.hom.app M ≫ cτx₂.hom.app (T_S.obj M) =
      T.map (cτx₁.hom.app M) ≫ dτ.hom.app (Lx₁.obj M) ≫ Lτ₂.map (dx.hom.app M))
    (hxs : ∀ M, dxs.hom.app M ≫ cxs₂.hom.app (T_S.obj M) =
      T.map (cxs₁.hom.app M) ≫ dx.hom.app (Ls₁.obj M) ≫ Lx₂.map (ds.hom.app M))
    {C₀ : S₁} {C : S₂} (c : T_S.obj C₀ ⟶ C) (act₀ : Ls₁.obj C₀ ⟶ C₀) (act : Ls₂.obj C ⟶ C)
    (hact : T_S.map act₀ ≫ c = ds.hom.app C₀ ≫ Ls₂.map c ≫ act)
    (e₁ : Lτx₁.obj C₀ ⟶ Lxs₁.obj C₀) (e₂' : Lτx₂.obj (T_S.obj C₀) ⟶ Lxs₂.obj (T_S.obj C₀))
    (e₂ : Lτx₂.obj C ⟶ Lxs₂.obj C)
    (hE : dτx.hom.app C₀ ≫ e₂' = T.map e₁ ≫ dxs.hom.app C₀)
    (he : Lτx₂.map c ≫ e₂ = e₂' ≫ Lxs₂.map c) :
    T.map (cτx₁.inv.app C₀ ≫ e₁ ≫ cxs₁.hom.app C₀ ≫ Lx₁.map act₀) ≫
        dx.hom.app C₀ ≫ Lx₂.map c =
      dτ.hom.app (Lx₁.obj C₀) ≫ Lτ₂.map (dx.hom.app C₀ ≫ Lx₂.map c) ≫
        (cτx₂.inv.app C ≫ e₂ ≫ cxs₂.hom.app C ≫ Lx₂.map act) := by
  have h1 : T.map (Lx₁.map act₀) ≫ dx.hom.app C₀ = dx.hom.app (Ls₁.obj C₀) ≫ Lx₂.map (T_S.map act₀) :=
    dx.hom.naturality act₀
  have h2 : T.map (cxs₁.hom.app C₀) ≫ dx.hom.app (Ls₁.obj C₀) ≫ Lx₂.map (ds.hom.app C₀) =
      dxs.hom.app C₀ ≫ cxs₂.hom.app (T_S.obj C₀) := (hxs C₀).symm
  have h3 : cxs₂.hom.app (T_S.obj C₀) ≫ Lx₂.map (Ls₂.map c) = Lxs₂.map c ≫ cxs₂.hom.app C :=
    (cxs₂.hom.naturality c).symm
  have h4 : T.map e₁ ≫ dxs.hom.app C₀ = dτx.hom.app C₀ ≫ e₂' := hE.symm
  have h5 : e₂' ≫ Lxs₂.map c = Lτx₂.map c ≫ e₂ := he.symm
  have h6 : T.map (cτx₁.inv.app C₀) ≫ dτx.hom.app C₀ =
      dτ.hom.app (Lx₁.obj C₀) ≫ Lτ₂.map (dx.hom.app C₀) ≫ cτx₂.inv.app (T_S.obj C₀) := by
    rw [← cancel_mono (cτx₂.hom.app (T_S.obj C₀)), Category.assoc, hτx]
    simp
  have h7 : cτx₂.inv.app (T_S.obj C₀) ≫ Lτx₂.map c = Lτ₂.map (Lx₂.map c) ≫ cτx₂.inv.app C :=
    (cτx₂.inv.naturality c).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h1, ← Functor.map_comp, hact, Functor.map_comp, Functor.map_comp,
    reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6,
    reassoc_of% h7]

end Transport

section Scalars

/-- A morphism `g'` corresponding to `g` under an identification `e⁻¹ : X' ⟶ T X` still
corresponds to it after the shift by `m`, through the commutation of `T` with the shift. -/
theorem shift_inv_comp_commShift_comp_map {D₁ D₂ : Type*} [Category D₁] [Category D₂]
    [HasShift D₁ ℤ] [HasShift D₂ ℤ] (T : D₁ ⥤ D₂) [T.CommShift ℤ] (m : ℤ) {X : D₁} {X' : D₂}
    (e : T.obj X ≅ X') (g : X ⟶ X) (g' : X' ⟶ X')
    (h : e.inv ≫ T.map g = g' ≫ e.inv) :
    ((shiftFunctor D₂ m).map e.inv ≫ (T.commShiftIso m).inv.app X) ≫
        T.map ((shiftFunctor D₁ m).map g) =
      (shiftFunctor D₂ m).map g' ≫
        ((shiftFunctor D₂ m).map e.inv ≫ (T.commShiftIso m).inv.app X) := by
  have hn : (shiftFunctor D₂ m).map (T.map g) ≫ (T.commShiftIso m).inv.app X =
      (T.commShiftIso m).inv.app X ≫ T.map ((shiftFunctor D₁ m).map g) :=
    (T.commShiftIso m).inv.naturality g
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

variable {E₁ E₂ C₁ C₂ : Type*} [Category E₁] [Category E₂] [Category C₁] [Category C₂]
  {T_Z : E₁ ⥤ E₂} {T : C₁ ⥤ C₂} {Lπ₁ : E₁ ⥤ C₁} {Lπ₂ : E₂ ⥤ C₂}

/-- If `ω ≫ T_Z(g) = g' ≫ ω`, then `ε ≫ T(Lπ₁ g) = Lπ₂(g') ≫ ε` for `ε = Lπ₂(ω) ≫ dπ⁻¹`. -/
theorem unit_comp_map_map_eq (dπ : Lπ₁ ⋙ T ≅ T_Z ⋙ Lπ₂) {W : E₁} {W' : E₂}
    (ω : W' ⟶ T_Z.obj W) (g : W ⟶ W) (g' : W' ⟶ W') (h : ω ≫ T_Z.map g = g' ≫ ω) :
    (Lπ₂.map ω ≫ dπ.inv.app W) ≫ T.map (Lπ₁.map g) =
      Lπ₂.map g' ≫ (Lπ₂.map ω ≫ dπ.inv.app W) := by
  have hn : Lπ₂.map (T_Z.map g) ≫ dπ.inv.app W = dπ.inv.app W ≫ T.map (Lπ₁.map g) :=
    dπ.inv.naturality g
  rw [Category.assoc, ← hn, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

omit [Category E₁] [Category E₂] in
/-- If `ε ≫ T(g) = g' ≫ ε`, then `ε ≫ T(g ≫ v) ≫ k = g' ≫ ε ≫ T(v) ≫ k`. -/
theorem comp_map_comp_comp_eq {A' : C₂} {B Q₀ : C₁} {Q : C₂} (ε : A' ⟶ T.obj B) (g : B ⟶ B)
    (g' : A' ⟶ A') (v : B ⟶ Q₀) (k : T.obj Q₀ ⟶ Q) (h : ε ≫ T.map g = g' ≫ ε) :
    ε ≫ T.map (g ≫ v) ≫ k = g' ≫ ε ≫ T.map v ≫ k := by
  rw [T.map_comp, Category.assoc, reassoc_of% h]

end Scalars

section Compose

/-- If `c` carries `u` to `act` (`u ≫ c = d ≫ Ls(c) ≫ act`) and `g` intertwines `act` and
`act'`, then `c ≫ g` carries `u` to `act'`. -/
theorem comp_comp_eq_of_comp_eq {C : Type*} [Category C] (Ls : C ⥤ C) {A B Y Y' : C}
    (u : A ⟶ B) (c : B ⟶ Y) (g : Y ⟶ Y') (d : A ⟶ Ls.obj B) (act : Ls.obj Y ⟶ Y)
    (act' : Ls.obj Y' ⟶ Y') (h : u ≫ c = d ≫ Ls.map c ≫ act) (hg : act ≫ g = Ls.map g ≫ act') :
    u ≫ c ≫ g = d ≫ Ls.map (c ≫ g) ≫ act' := by
  rw [reassoc_of% h, hg, Functor.map_comp, Category.assoc]

end Compose

end Langlands.CategoryTheory
