import Langlands.AbelianScheme.Pinching.Picard

/-! # Functoriality of the twisted modules of a pinching -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.Pinching

variable {Y Y' : Scheme.{u}} {I E : Type} {β : Bool → E → I}

/-- A morphism of pinching data with the same component and node indices. -/
structure Map (D' : Pinching Y' β) (D : Pinching Y β) where
  f : Y' ⟶ Y
  c : ∀ i, D'.C i ⟶ D.C i
  t : D'.T ⟶ D.T
  comp_π : ∀ i, c i ≫ D.π i = D'.π i ≫ f
  comp_σ : ∀ b e, D'.σ b e ≫ c (β b e) = t ≫ D.σ b e

namespace Map

variable {D' : Pinching Y' β} {D : Pinching Y β} (F : Map D' D)

theorem comp_τ (e : E) : F.t ≫ D.τ e = D'.τ e ≫ F.f := by
  simp only [τ]
  rw [← Category.assoc, ← F.comp_σ, Category.assoc, F.comp_π, Category.assoc]

/-- The pullbacks of the component functions over an open `U`. -/
def componentApp (i : I) (U : Y.Opens) :
    Γ(D.C i, D.π i ⁻¹ᵁ U) ⟶ Γ(D'.C i, D'.π i ⁻¹ᵁ F.f ⁻¹ᵁ U) :=
  (F.c i).appLE _ _ (by
    change (D'.π i ≫ F.f) ⁻¹ᵁ U ≤ (F.c i ≫ D.π i) ⁻¹ᵁ U
    rw [F.comp_π])

/-- Pull back a function on the part of the node `e` lying over `U`. -/
def nodeApp (e : E) (U : Y.Opens) : Γ(D.T, D.N e U) ⟶ Γ(D'.T, D'.N e (F.f ⁻¹ᵁ U)) :=
  F.t.appLE _ _ (by
    change (D'.τ e ≫ F.f) ⁻¹ᵁ U ≤ (F.t ≫ D.τ e) ⁻¹ᵁ U
    rw [F.comp_τ])

theorem appLE_eq_of_eq {Z W : Scheme.{u}} {g h : W ⟶ Z} (e : g = h)
    {U : Z.Opens} {V : W.Opens} (hg : V ≤ g ⁻¹ᵁ U) (hh : V ≤ h ⁻¹ᵁ U) :
    g.appLE U V hg = h.appLE U V hh := by subst e; rfl

theorem ev_componentApp (b : Bool) (e : E) (U : Y.Opens)
    (s : Γ(D.C (β b e), D.π (β b e) ⁻¹ᵁ U)) :
    D'.ev b e (F.f ⁻¹ᵁ U) (F.componentApp _ U s) = F.nodeApp e U (D.ev b e U s) := by
  simp only [componentApp, nodeApp, ev, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun g : Γ(D.C (β b e), D.π (β b e) ⁻¹ᵁ U) ⟶
    Γ(D'.T, D'.N e (F.f ⁻¹ᵁ U)) ↦ g s) (appLE_eq_of_eq (F.comp_σ b e) _ _)

theorem componentApp_app (i : I) (U : Y.Opens) (a : Γ(Y, U)) :
    F.componentApp i U ((D.π i).app U a) = (D'.π i).app (F.f ⁻¹ᵁ U) (F.f.app U a) := by
  suffices he : (D.π i).app U ≫ F.componentApp i U =
      F.f.app U ≫ (D'.π i).app (F.f ⁻¹ᵁ U) from
    congrArg (fun g : Γ(Y, U) ⟶ Γ(D'.C i, D'.π i ⁻¹ᵁ F.f ⁻¹ᵁ U) ↦ g a) he
  let V := D'.π i ⁻¹ᵁ F.f ⁻¹ᵁ U
  have h : V ≤ (F.c i ≫ D.π i) ⁻¹ᵁ U := by
    rw [F.comp_π]
    exact le_rfl
  calc
    (D.π i).app U ≫ F.componentApp i U =
        (F.c i ≫ D.π i).appLE U V h :=
      (Scheme.Hom.comp_appLE (F.c i) (D.π i) U V h).symm
    _ = (D'.π i ≫ F.f).appLE U V le_rfl := appLE_eq_of_eq (F.comp_π i) h le_rfl
    _ = F.f.app U ≫ (D'.π i).app (F.f ⁻¹ᵁ U) := (D'.π i ≫ F.f).appLE_eq_app

theorem componentApp_map (i : I) {U V : Y.Opens} (h : V ≤ U)
    (s : Γ(D.C i, D.π i ⁻¹ᵁ U)) :
    F.componentApp i V ((D.C i).presheaf.map (homOfLE ((D.π i).preimage_mono h)).op s) =
      (D'.C i).presheaf.map (homOfLE ((D'.π i).preimage_mono (F.f.preimage_mono h))).op
        (F.componentApp i U s) := by
  simp only [componentApp, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The family of node units pulled back along the map of bases. -/
def units (w : E → Γ(D.T, ⊤)ˣ) : E → Γ(D'.T, ⊤)ˣ :=
  fun e ↦ Units.map F.t.appTop.hom.toMonoidHom (w e)

theorem nodeApp_tw (w : E → Γ(D.T, ⊤)ˣ) (e : E) (U : Y.Opens) :
    F.nodeApp e U (D.tw (D.unitValues w) e U) =
      D'.tw (D'.unitValues (F.units w)) e (F.f ⁻¹ᵁ U) := by
  change F.t.appLE _ _ _ (D.T.presheaf.map (homOfLE le_top).op (w e).val) =
    D'.T.presheaf.map (homOfLE le_top).op (F.t.appTop (w e).val)
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rfl

variable (w : E → Γ(D.T, ⊤)ˣ)

/-- Pulling back a section of a twisted module pulls back all its component functions. -/
def mapSection {U : Y.Opens} (s : Γ(D.K (D.unitValues w), U)) :
    Γ(D'.K (D'.unitValues (F.units w)), F.f ⁻¹ᵁ U) :=
  ⟨fun i ↦ F.componentApp i U (kVal s i), fun e ↦ by
    change D'.ev true e _ (F.componentApp _ U (kVal s _)) =
      D'.tw _ e _ * D'.ev false e _ (F.componentApp _ U (kVal s _))
    rw [F.ev_componentApp, F.ev_componentApp, kVal_compat s, map_mul, F.nodeApp_tw]⟩

theorem kVal_mapSection {U : Y.Opens} (s : Γ(D.K (D.unitValues w), U)) (i : I) :
    kVal (F.mapSection w s) i = F.componentApp i U (kVal s i) := rfl

/-- Pullback of component functions as a morphism to the pushforward of the target module. -/
def toPushforward : D.K (D.unitValues w) ⟶ (pushforward F.f).obj (D'.K (D'.unitValues (F.units w))) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := F.mapSection w (U := U.unop)
          map_zero' := kVal_ext fun _ ↦ map_zero _
          map_add' _ _ := kVal_ext fun _ ↦ map_add _ _ _ }
      naturality U V i := by
        ext s
        apply kVal_ext
        intro j
        exact F.componentApp_map j i.unop.le (kVal s j) }
    fun U a s ↦ kVal_ext fun i ↦ by
      change Γ(Y, U.unop) at a
      change Γ(D.K (D.unitValues w), U.unop) at s
      change F.componentApp i U.unop ((D.π i).app U.unop a * kVal s i) =
        (D'.π i).app (F.f ⁻¹ᵁ U.unop) (F.f.app U.unop a) * F.componentApp i U.unop (kVal s i)
      rw [map_mul, F.componentApp_app]⟩

/-- The pullback comparison morphism of twisted modules. -/
def pullbackHom : (pullback F.f).obj (D.K (D.unitValues w)) ⟶ D'.K (D'.unitValues (F.units w)) :=
  ((pullbackPushforwardAdjunction F.f).homEquiv _ _).symm (F.toPushforward w)

theorem pullbackHom_app {U : Y.Opens} (s : Γ(D.K (D.unitValues w), U)) :
    (F.pullbackHom w).app (F.f ⁻¹ᵁ U) (pullbackSection F.f s) = F.mapSection w s :=
  adjoint_app_pullbackSection (F.toPushforward w) s

theorem isIso_pullbackHom (hD : D.IsPinching) (hD' : D'.IsPinching)
    (h : D.HasLocalUnits (D.unitValues w)) : IsIso (F.pullbackHom w) := by
  apply isIso_of_local_generators
  intro y
  obtain ⟨U, hy, s, hs⟩ := h (F.f y)
  refine ⟨F.f ⁻¹ᵁ U, hy, pullbackSection F.f s,
    (D.isFreeGenerator_of_isUnit _ hD s hs).pullback_unit_app F.f, ?_⟩
  rw [F.pullbackHom_app]
  exact D'.isFreeGenerator_of_isUnit _ hD' _ fun i ↦ (hs i).map (F.componentApp i U).hom

theorem pic_map (hD : D.IsPinching) (hD' : D'.IsPinching)
    (h : ∀ v : E → Γ(D.T, ⊤)ˣ, D.HasLocalUnits (D.unitValues v))
    (h' : ∀ v : E → Γ(D'.T, ⊤)ˣ, D'.HasLocalUnits (D'.unitValues v)) :
    Scheme.Pic.map F.f (D.pic hD h w) = D'.pic hD' h' (F.units w) := by
  have := F.isIso_pullbackHom w hD hD' (h w)
  obtain ⟨e⟩ := (D.pic_eq_iff hD h (D.pic hD h w) w).1 rfl
  exact (D'.pic_eq_iff hD' h' _ _).2 ⟨fromSkeletonToSkeletonIso _ ≪≫
    (pullback F.f).mapIso e ≪≫ asIso (F.pullbackHom w)⟩

end Map

end Langlands.AbelianScheme.Pinching
