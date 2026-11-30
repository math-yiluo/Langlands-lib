import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyLift

/-!
# Monodromy of lisse sheaves and change of the field of the geometric points

weil-conjectures's monodromy of lisse sheaves `universalLisseMonodromy l Y Ω` transports stalks at
geometric points with values in the algebraic closure of a fixed field `Ω`. For a morphism
`a : Spec Ω̄₁ ⟶ Spec Ω̄` and a geometric point `t : Spec Ω̄ ⟶ Y`, this module compares the
monodromy for `Ω` at `t` with the monodromy for `Ω₁` at `a ≫ t`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.UniversalCover

open FiniteEtale

variable {Y : Scheme.{u}} [ConnectedSpace Y] [CompactSpace Y] [QuasiSeparatedSpace Y]
  {K K' : Type u} [Field K] [IsSepClosed K] [Field K'] [IsSepClosed K']

section FieldTransport

variable {y y' : Spec (.of K) ⟶ Y} {z z' : Spec (.of K') ⟶ Y}

/-- The morphism of universal covers `Ỹ_y ⟶ Ỹ_z` along a path `τ : F_y ≅ F_z` between geometric
points with values in possibly different fields: its component at a pointed Galois cover `(A, a)`
of the system at `z` is the `Y`-morphism `Ỹ_y ⟶ A` corresponding to `τ⁻¹ a`. For geometric
points with values in the same field this is weil-conjectures's `transportHom`. -/
def fieldTransportHom (τ : fiber y ≅ fiber z) : cover y ⟶ cover z :=
  limit.lift (diagram z)
    { pt := cover y
      π :=
        { app j := toObj y ((obj z).obj j) (τ.inv.app _ (point z j))
          naturality j j' f := (Category.id_comp _).trans (by
            change _ = toObj y _ _ ≫ ((obj z).map f).hom.left
            rw [toObj_comp, ← map_point z f]
            congr 1
            exact ConcreteCategory.congr_hom (τ.inv.naturality ((obj z).map f)) _) } }

/-- The morphism along `τ` followed by the `Y`-morphism corresponding to `x ∈ F_z(P)` is the
`Y`-morphism corresponding to `τ⁻¹ x ∈ F_y(P)`. -/
lemma fieldTransportHom_toObj (τ : fiber y ≅ fiber z) (P : Y.FiniteEtale) (x : (fiber z).obj P) :
    fieldTransportHom τ ≫ toObj z P x = toObj y P (τ.inv.app P x) := by
  obtain ⟨j, g, rfl⟩ := exists_hom_point z P x
  rw [← π_comp_eq_toObj z j g]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g.hom.left) (limit.lift_π _ _))).trans
    ((toObj_comp y g _).trans
      (congrArg (toObj y P) (ConcreteCategory.congr_hom (τ.inv.naturality g) _).symm))

/-- The morphism along a path is a `Y`-morphism. -/
lemma fieldTransportHom_proj (τ : fiber y ≅ fiber z) :
    fieldTransportHom τ ≫ proj z = proj y := by
  rw [proj, ← Category.assoc, fieldTransportHom, limit.lift_π]
  exact toObj_hom y _ _

/-- A transport at the source followed by the morphism along a path is the morphism along the
composite path. -/
lemma transportHom_comp_fieldTransportHom (σ : fiber y ≅ fiber y') (τ : fiber y' ≅ fiber z) :
    transportHom σ ≫ fieldTransportHom τ = fieldTransportHom (σ ≪≫ τ) :=
  hom_ext z fun P x ↦ by
    rw [Category.assoc, fieldTransportHom_toObj, transportHom_toObj, fieldTransportHom_toObj]
    rfl

/-- The morphism along a path followed by a transport at the target is the morphism along the
composite path. -/
lemma fieldTransportHom_comp_transportHom (τ : fiber y ≅ fiber z) (ρ : fiber z ≅ fiber z') :
    fieldTransportHom τ ≫ transportHom ρ = fieldTransportHom (τ ≪≫ ρ) :=
  hom_ext z' fun P x ↦ by
    rw [Category.assoc, transportHom_toObj, fieldTransportHom_toObj, fieldTransportHom_toObj]
    rfl

end FieldTransport

section Precomp

variable (a : Spec (.of K') ⟶ Spec (.of K)) (y : Spec (.of K) ⟶ Y)

/-- The path `F_y ≅ F_{a ≫ y}` from a geometric point `y : Spec K ⟶ Y` to its composite with a
morphism `a : Spec K' ⟶ Spec K`: it sends a point `x` of a fibre at `y` to `a ≫ x`. -/
def precompPath : fiber y ≅ fiber (a ≫ y) :=
  liftPath y (a ≫ pt y) (by rw [Category.assoc, pt_proj])

@[simp]
lemma precompPath_hom_app_left (P : Y.FiniteEtale) (x : (fiber y).obj P) :
    ((precompPath a y).hom.app P x).left = a ≫ x.left := by
  rw [precompPath, liftPath_hom_app_left, Category.assoc, pt_toObj]
  rfl

/-- The morphism of universal covers `Ỹ_{a ≫ y} ⟶ Ỹ_y` over `Y` sending the base point to
`a ≫ ỹ`. -/
def precompMap : cover (a ≫ y) ⟶ cover y :=
  fieldTransportHom (precompPath a y).symm

lemma precompMap_proj : precompMap a y ≫ proj y = proj (a ≫ y) :=
  fieldTransportHom_proj _

lemma pt_precompMap : pt (a ≫ y) ≫ precompMap a y = a ≫ pt y :=
  hom_ext y fun P x ↦ by
    rw [Category.assoc, precompMap, fieldTransportHom_toObj, pt_toObj, Category.assoc, pt_toObj]
    exact precompPath_hom_app_left a y P x

/-- The morphism `Ỹ_{a ≫ y} ⟶ Ỹ_y` intertwines the transports along loops `g₁` at `a ≫ y` and
`g` at `y` which correspond under the path `precompPath a y`. -/
lemma precompMap_comp_transport_inv (g : fiber y ≅ fiber y) (g₁ : fiber (a ≫ y) ≅ fiber (a ≫ y))
    (h : g ≪≫ precompPath a y = precompPath a y ≪≫ g₁) :
    precompMap a y ≫ (transport g).inv = (transport g₁).inv ≫ precompMap a y := by
  rw [transport_inv, transport_inv, precompMap, fieldTransportHom_comp_transportHom,
    transportHom_comp_fieldTransportHom]
  congr 1
  rw [← Iso.trans_symm, ← Iso.trans_symm, h]

end Precomp

end AlgebraicGeometry.Scheme.UniversalCover

namespace AlgebraicGeometry.ProEtale

open Scheme Scheme.FiniteEtale

attribute [local instance] Abelian.hasFiniteBiproducts

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} [IsLocallyNoetherian Y] [CompactSpace Y]
  [IsRegular Y] [ConnectedSpace Y] {Ω Ω₁ : Type u} [Field Ω] [Field Ω₁]
  (a : Spec (.of (AlgebraicClosure Ω₁)) ⟶ Spec (.of (AlgebraicClosure Ω)))
  (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y)

omit [IsRegular Y] in
lemma fieldChange_lift_proj :
    (a ≫ UniversalCover.pt t) ≫ (Scheme.universalCovers Y Ω).proj t = a ≫ t :=
  (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (UniversalCover.pt_proj t))

/-- The identification `G_t ≅ G_{a ≫ t}` of the stalks of a lisse sheaf at a geometric point
`t : Spec Ω̄ ⟶ Y` and at its composite with `a : Spec Ω̄₁ ⟶ Spec Ω̄`: both are the sections of
`G` over the universal cover at `t`, restricted along `t̃` and along `a ≫ t̃`. -/
def fieldChangeStalkIso (G : LisseSheaf l Y) :
    (lisseStalk l t).obj G ≅ (lisseStalk l (a ≫ t)).obj G :=
  liftStalkIso (Ω₁ := Ω) (Ω := AlgebraicClosure Ω₁) t (a ≫ UniversalCover.pt t)
    (fieldChange_lift_proj a t) G

omit [IsRegular Y] in
/-- The restriction along `a ≫ t̃` is the restriction along `Ỹ_{a ≫ t} ⟶ Ỹ_t` followed by the
restriction to the base point of `Ỹ_{a ≫ t}`. -/
lemma liftRes_fieldChange (F : Sheaf (ProEt.topology Y) (WeilCoefficients.{u} l)) :
    (liftRes l t (a ≫ UniversalCover.pt t) (fieldChange_lift_proj a t)).app F =
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app F ≫
        ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app F := by
  have e : (UniversalCover.pt (a ≫ t) ≫ UniversalCover.precompMap a t) ≫
      UniversalCover.proj t = a ≫ t := by
    rw [UniversalCover.pt_precompMap]
    exact fieldChange_lift_proj a t
  rw [Scheme.UniversalCovers.ptRes_app]
  change (resOver _ (a ≫ UniversalCover.pt t) (fieldChange_lift_proj a t)).app F = _
  exact ((resOver_comp _ (UniversalCover.pt (a ≫ t)) (UniversalCover.precompMap a t)
    (UniversalCover.pt_proj (a ≫ t)) (UniversalCover.precompMap_proj a t) e F).trans
    (congrArg (fun φ ↦ φ.app F) (resOver_congr _ (UniversalCover.pt_precompMap a t) e
      (fieldChange_lift_proj a t)))).symm

/-- **Monodromy and change of the field of the geometric points.** Let `g` be a loop at
`t : Spec Ω̄ ⟶ Y` and `g₁` a loop at `a ≫ t`, for `a : Spec Ω̄₁ ⟶ Spec Ω̄`, which correspond
under the path `F_t ≅ F_{a ≫ t}`, `x ↦ a ≫ x`. Then the identification `G_t ≅ G_{a ≫ t}`
intertwines the monodromy of `g` for the universal covers at `Ω̄`-points with the monodromy of
`g₁` for the universal covers at `Ω̄₁`-points. -/
theorem mono_comp_fieldChangeStalkIso (g : fiber t ≅ fiber t)
    (g₁ : fiber (a ≫ t) ≅ fiber (a ≫ t))
    (h : g ≪≫ UniversalCover.precompPath a t = UniversalCover.precompPath a t ≪≫ g₁)
    (G : LisseSheaf l Y) :
    ((universalLisseMonodromy l Y Ω).mono g).hom.app G ≫ (fieldChangeStalkIso a t G).hom =
      (fieldChangeStalkIso a t G).hom ≫ ((universalLisseMonodromy l Y Ω₁).mono g₁).hom.app G := by
  have hU : ∀ (y : Spec (.of (AlgebraicClosure Ω)) ⟶ Y) (G : LisseSheaf l Y), ∃ n : ℕ,
      Nonempty (((Scheme.universalCovers Y Ω).proj y)^*ᵃ[l].obj G.obj ≅
        ⨁ fun _ : Fin n ↦ AdicSheaf.unit l ((Scheme.universalCovers Y Ω).cover y)) :=
    fun y G ↦ IsAdicLisseSheaf.exists_iso_upperStar_universalCover _ y G.property
  have hU₁ : ∀ (y : Spec (.of (AlgebraicClosure Ω₁)) ⟶ Y) (G : LisseSheaf l Y), ∃ n : ℕ,
      Nonempty (((Scheme.universalCovers Y Ω₁).proj y)^*ᵃ[l].obj G.obj ≅
        ⨁ fun _ : Fin n ↦ AdicSheaf.unit l ((Scheme.universalCovers Y Ω₁).cover y)) :=
    fun y G ↦ IsAdicLisseSheaf.exists_iso_upperStar_universalCover _ y G.property
  have := Scheme.UniversalCovers.isIso_ptRes_app (U := Scheme.universalCovers Y Ω) hU t G
  have e₁ : (UniversalCover.precompMap a t ≫ (UniversalCover.transport g).inv) ≫
      UniversalCover.proj t = UniversalCover.proj (a ≫ t) := by
    rw [Category.assoc]
    exact (congrArg (UniversalCover.precompMap a t ≫ ·)
      ((Scheme.universalCovers Y Ω).transport_inv_proj g)).trans
        (UniversalCover.precompMap_proj a t)
  have e₂ : ((UniversalCover.transport g₁).inv ≫ UniversalCover.precompMap a t) ≫
      UniversalCover.proj t = UniversalCover.proj (a ≫ t) := by
    rw [Category.assoc, UniversalCover.precompMap_proj]
    exact (Scheme.universalCovers Y Ω₁).transport_inv_proj g₁
  -- the restriction along `Ỹ_{a ≫ t} ⟶ Ỹ_t` intertwines the transports of sections
  have key : ((Scheme.universalCovers Y Ω).transportRes l g).hom.app G.obj.X ≫
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
        G.obj.X =
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
        G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).transportRes l g₁).hom.app G.obj.X := by
    rw [Scheme.UniversalCovers.transportRes_hom_app, Scheme.UniversalCovers.transportRes_hom_app]
    exact ((resOver_comp _ (UniversalCover.precompMap a t) (UniversalCover.transport g).inv
      (UniversalCover.precompMap_proj a t)
      ((Scheme.universalCovers Y Ω).transport_inv_proj g) e₁ G.obj.X).trans
      (congrArg (fun φ ↦ φ.app G.obj.X) (resOver_congr _
        (UniversalCover.precompMap_comp_transport_inv a t g g₁ h) e₁ e₂))).trans
      (resOver_comp _ (UniversalCover.transport g₁).inv (UniversalCover.precompMap a t)
        ((Scheme.universalCovers Y Ω₁).transport_inv_proj g₁)
        (UniversalCover.precompMap_proj a t) e₂ G.obj.X).symm
  have hθ : ((Scheme.universalCovers Y Ω).ptRes l t).app G.obj.X ≫
      (fieldChangeStalkIso a t G).hom =
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
        G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app G.obj.X :=
    (ptRes_app_comp_liftStalkIso_hom t _ (fieldChange_lift_proj a t) G).trans
      (liftRes_fieldChange a t G.obj.X)
  have h₁ := Scheme.UniversalCovers.ptRes_app_comp_monoIso_hom_app
    (U := Scheme.universalCovers Y Ω) hU g G
  have h₂ := Scheme.UniversalCovers.ptRes_app_comp_monoIso_hom_app
    (U := Scheme.universalCovers Y Ω₁) hU₁ g₁ G
  have hepi : Epi (((Scheme.universalCovers Y Ω).ptRes l t).app G.obj.X) :=
    IsIso.epi_of_iso _
  refine hepi.left_cancellation _ _ ?_
  have s₁ : ((Scheme.universalCovers Y Ω).ptRes l t).app G.obj.X ≫
      ((universalLisseMonodromy l Y Ω).mono g).hom.app G ≫ (fieldChangeStalkIso a t G).hom =
      ((Scheme.universalCovers Y Ω).transportRes l g).hom.app G.obj.X ≫
        (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
          G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app G.obj.X :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (fieldChangeStalkIso a t G).hom) h₁)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hθ))
  have s₂ : ((Scheme.universalCovers Y Ω).transportRes l g).hom.app G.obj.X ≫
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
        G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app G.obj.X =
      (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
        G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app G.obj.X ≫
          ((universalLisseMonodromy l Y Ω₁).mono g₁).hom.app G :=
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) h₂.symm)
  have s₃ : (resOver _ (UniversalCover.precompMap a t) (UniversalCover.precompMap_proj a t)).app
      G.obj.X ≫ ((Scheme.universalCovers Y Ω₁).ptRes l (a ≫ t)).app G.obj.X ≫
        ((universalLisseMonodromy l Y Ω₁).mono g₁).hom.app G =
      ((Scheme.universalCovers Y Ω).ptRes l t).app G.obj.X ≫
        (fieldChangeStalkIso a t G).hom ≫ ((universalLisseMonodromy l Y Ω₁).mono g₁).hom.app G :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hθ.symm)).trans
      (Category.assoc _ _ _)
  exact s₁.trans (s₂.trans s₃)

open LisseMonodromy in
/-- The `ℚ̄_ℓ`-linear identification `G_t ≃ G_{a ≫ t}` of stalks. -/
abbrev fieldChangeStalkLinearEquiv (G : LisseSheaf l Y) :
    StalkSpace t G ≃ₗ[PadicAlgCl l] StalkSpace (a ≫ t) G :=
  WeilCoefficients.linearEquivOfIso (fieldChangeStalkIso a t G)

open LisseMonodromy in
/-- The identification `G_t ≃ G_{a ≫ t}` intertwines the transports along loops `g` at `t` and
`g₁` at `a ≫ t` which correspond under the path `F_t ≅ F_{a ≫ t}`. -/
theorem fieldChangeStalkLinearEquiv_monoLinear (g : fiber t ≅ fiber t)
    (g₁ : fiber (a ≫ t) ≅ fiber (a ≫ t))
    (h : g ≪≫ UniversalCover.precompPath a t = UniversalCover.precompPath a t ≪≫ g₁)
    (G : LisseSheaf l Y) (v : StalkSpace t G) :
    fieldChangeStalkLinearEquiv a t G ((universalLisseMonodromy l Y Ω).monoLinear g G v) =
      (universalLisseMonodromy l Y Ω₁).monoLinear g₁ G (fieldChangeStalkLinearEquiv a t G v) := by
  have h := congrArg (fun φ ↦ ((WeilCoefficients.toModuleCat l).map φ).hom v)
    (mono_comp_fieldChangeStalkIso a t g g₁ h G)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

open LisseMonodromy in
/-- **Triviality of the monodromy and change of the field of the geometric points.** If the
conjugate under the path `F_t ≅ F_{a ≫ t}` of an automorphism `h` of the fibre functor at
`a ≫ t` acts trivially on the stalk `G_t` through the monodromy for `Ω̄`-points, then `h` acts
trivially on the stalk `G_{a ≫ t}` through the monodromy for `Ω̄₁`-points. -/
theorem rep_eq_self_of_fieldChange (G : LisseSheaf l Y) (h : Aut (fiber (a ≫ t)))
    (hG : ∀ v, (universalLisseMonodromy l Y Ω).rep t G
      (Aut.autMulEquivOfIso (UniversalCover.precompPath a t).symm h) v = v)
    (w : StalkSpace (a ≫ t) G) : (universalLisseMonodromy l Y Ω₁).rep (a ≫ t) G h w = w := by
  obtain ⟨v, rfl⟩ := (fieldChangeStalkLinearEquiv a t G).surjective w
  have hrel : (Aut.autMulEquivOfIso (UniversalCover.precompPath a t).symm h).asIso ≪≫
      UniversalCover.precompPath a t = UniversalCover.precompPath a t ≪≫ h.asIso := by
    ext P x
    simp [Aut.autMulEquivOfIso]
  exact (fieldChangeStalkLinearEquiv_monoLinear a t _ h.asIso hrel G v).symm.trans
    (congrArg (fieldChangeStalkLinearEquiv a t G) (hG v))

end AlgebraicGeometry.ProEtale
