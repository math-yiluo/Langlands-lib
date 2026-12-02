import Langlands.AbelianScheme.Pinching.Basic
import WeilConjectures.AlgebraicGeometry.Picard.Group
import WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeGenerator

/-! # The Picard classes attached to a pinching datum -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.Pinching

variable {Y : Scheme.{u}} {I E : Type} {β : Bool → E → I} (D : Pinching Y β)

/-- The ring-valued family underlying a family of node units. -/
abbrev unitValues (w : E → Γ(D.T, ⊤)ˣ) : E → Γ(D.T, ⊤) := fun e ↦ (w e).val

variable (hD : D.IsPinching)
  (hunits : ∀ w : E → Γ(D.T, ⊤)ˣ, D.HasLocalUnits (D.unitValues w))

/-- The Picard class of the module with branch ratios prescribed by `w`. -/
def pic (w : E → Γ(D.T, ⊤)ˣ) : Y.Pic :=
  letI := (D.isInvertible_K _ hD (hunits w))
  letI := Scheme.Modules.IsInvertible.of_sheafOfModules (D.K (D.unitValues w))
  Scheme.Pic.ofIsInvertible (D.K (D.unitValues w))

theorem pic_eq_iff (L : Y.Pic) (w : E → Γ(D.T, ⊤)ˣ) :
    L = D.pic hD hunits w ↔
      Nonempty ((fromSkeleton Y.Modules).obj L.val ≅ D.K (D.unitValues w)) := by
  let := D.isInvertible_K _ hD (hunits w)
  let := Scheme.Modules.IsInvertible.of_sheafOfModules (D.K (D.unitValues w))
  exact Scheme.Pic.eq_ofIsInvertible_iff _ _

private theorem tw_mul (w v : E → Γ(D.T, ⊤)ˣ) (e : E) (U : Y.Opens) :
    D.tw (D.unitValues (w * v)) e U =
      D.tw (D.unitValues w) e U * D.tw (D.unitValues v) e U := map_mul _ _ _

/-- Multiplication of component functions gives the product of locally generating sections. -/
def mulSection {U : Y.Opens} {w v : E → Γ(D.T, ⊤)ˣ}
    (s : Γ(D.K (D.unitValues w), U)) (t : Γ(D.K (D.unitValues v), U)) :
    Γ(D.K (D.unitValues (w * v)), U) :=
  ⟨fun i ↦ kVal s i * kVal t i, fun e ↦ by
    change D.ev true e U (_ * _) = D.tw (D.unitValues (w * v)) e U * D.ev false e U (_ * _)
    rw [map_mul, map_mul, kVal_compat s, kVal_compat t, D.tw_mul]
    ac_rfl⟩

@[simp] lemma kVal_mulSection {U : Y.Opens} {w v : E → Γ(D.T, ⊤)ˣ}
    (s : Γ(D.K (D.unitValues w), U)) (t : Γ(D.K (D.unitValues v), U)) (i : I) :
    kVal (D.mulSection s t) i = kVal s i * kVal t i := rfl

include hD hunits in
/-- Tensor products of the twisted modules multiply their branch ratios. -/
theorem nonempty_tensorIso (w v : E → Γ(D.T, ⊤)ˣ) :
    Nonempty (D.K (D.unitValues w) ⊗ D.K (D.unitValues v) ≅ D.K (D.unitValues (w * v))) := by
  choose U hU s hs using hunits w
  choose V hV t ht using hunits v
  let W (y : Y) := U y ⊓ V y
  let a (y : Y) : Γ(D.K (D.unitValues w), W y) :=
    (D.K (D.unitValues w)).presheaf.map (homOfLE inf_le_left).op (s y)
  let b (y : Y) : Γ(D.K (D.unitValues v), W y) :=
    (D.K (D.unitValues v)).presheaf.map (homOfLE inf_le_right).op (t y)
  have hau (y : Y) (i : I) : IsUnit (kVal (a y) i) := (hs y i).map _
  have hbu (y : Y) (i : I) : IsUnit (kVal (b y) i) := (ht y i).map _
  have ha (y : Y) := D.isFreeGenerator_of_isUnit _ hD (a y) (hau y)
  have hb (y : Y) := D.isFreeGenerator_of_isUnit _ hD (b y) (hbu y)
  have hm (y : Y) := D.isFreeGenerator_of_isUnit _ hD (D.mulSection (a y) (b y))
    (fun i ↦ (hau y i).mul (hbu y i))
  have hcov : iSup W = ⊤ := top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hU y, hV y⟩
  refine ⟨isoOfIsFreeGenerator hcov (fun y ↦ (ha y).tmulSection (hb y)) hm
    (tmulSection_transition_of_isFreeGenerator ha hb fun y z O hy hz ↦ ?_)⟩
  obtain ⟨r, hr⟩ := ((ha z).map hz).exists_smul_eq
    ((D.K (D.unitValues w)).presheaf.map (homOfLE hy).op (a y))
  obtain ⟨r', hr'⟩ := ((hb z).map hz).exists_smul_eq
    ((D.K (D.unitValues v)).presheaf.map (homOfLE hy).op (b y))
  refine ⟨r, r', hr, hr', kVal_ext fun i ↦ ?_⟩
  have hri := congrArg (fun x ↦ kVal x i) hr
  have hri' := congrArg (fun x ↦ kVal x i) hr'
  simp only [kVal_smul, kVal_map] at hri hri' ⊢
  simp only [kVal_mulSection, map_mul]
  rw [← hri, ← hri']
  ac_rfl

theorem pic_mul (w v : E → Γ(D.T, ⊤)ˣ) :
    D.pic hD hunits (w * v) = D.pic hD hunits w * D.pic hD hunits v := by
  let (a : E → Γ(D.T, ⊤)ˣ) : SheafOfModules.IsInvertible.{u,u,u} (D.K (D.unitValues a)) :=
    D.isInvertible_K _ hD (hunits a)
  let (a : E → Γ(D.T, ⊤)ˣ) : (D.K (D.unitValues a)).IsInvertible :=
    Scheme.Modules.IsInvertible.of_sheafOfModules _
  change Scheme.Pic.ofIsInvertible _ = Scheme.Pic.ofIsInvertible (D.K (D.unitValues w)) *
    Scheme.Pic.ofIsInvertible (D.K (D.unitValues v))
  obtain ⟨e⟩ := D.nonempty_tensorIso hD hunits w v
  rw [← Scheme.Pic.ofIsInvertible_tensorObj]
  exact Scheme.Pic.ofIsInvertible_eq_of_iso e.symm

/-- An adjoint morphism on a pulled-back section acts by the original morphism on the section. -/
lemma adjoint_app_pullbackSection {Z X : Scheme.{u}} {f : Z ⟶ X}
    {M : X.Modules} {N : Z.Modules} (φ : M ⟶ (pushforward f).obj N)
    {U : X.Opens} (s : Γ(M, U)) :
    (((pullbackPushforwardAdjunction f).homEquiv _ _).symm φ).app (f ⁻¹ᵁ U)
      (pullbackSection f s) = φ.app U s := by
  have e := congr(Hom.app
    $(((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply φ) U s)
  rw [Adjunction.homEquiv_unit, Hom.comp_app, ConcreteCategory.comp_apply,
    pushforward_map_app] at e
  exact e

/-- A morphism which carries free generators to free generators on a neighbourhood of each
point is an isomorphism. -/
lemma isIso_of_local_generators {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N)
    (h : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧ ∃ s : Γ(M, U), IsFreeGenerator s ∧
      IsFreeGenerator (φ.app U s)) : IsIso φ := by
  apply φ.isIso_of_forall_bijective_app
  intro x
  obtain ⟨U, hx, s, hs, hφ⟩ := h x
  refine ⟨U, hx, fun W hW ↦ ?_⟩
  have hcomp : (fun r : Γ(Z, W) ↦ r • N.presheaf.map (homOfLE hW).op (φ.app U s)) =
      φ.app W ∘ (fun r : Γ(Z, W) ↦ r • M.presheaf.map (homOfLE hW).op s) := by
    funext r
    simp only [Function.comp_apply, Hom.app_smul, Hom.app_presheaf_map]
  have hb := hφ W hW
  rw [hcomp] at hb
  exact (Function.Bijective.of_comp_iff _ (hs W hW)).1 hb

variable (w : E → Γ(D.T, ⊤)ˣ)

/-- Projection from the twisted module to the structure sheaf of the `i`-th component. -/
def componentProjection (i : I) : D.K (D.unitValues w) ⟶ (pushforward (D.π i)).obj (unit (D.C i)) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s ↦ kVal (U := U.unop) s i
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := rfl }
    fun _ _ _ ↦ rfl⟩

/-- Pulling the twisted module to a component, its sections map to their component functions. -/
def componentHom (i : I) : (pullback (D.π i)).obj (D.K (D.unitValues w)) ⟶ unit (D.C i) :=
  ((pullbackPushforwardAdjunction (D.π i)).homEquiv _ _).symm (D.componentProjection w i)

lemma componentHom_app {U : Y.Opens} (s : Γ(D.K (D.unitValues w), U)) (i : I) :
    (D.componentHom w i).app (D.π i ⁻¹ᵁ U) (pullbackSection (D.π i) s) = kVal s i :=
  adjoint_app_pullbackSection (D.componentProjection w i) s

/-- The unit of the structure sheaf is freely generated by each invertible section. -/
lemma isFreeGenerator_unit_of_isUnit {Z : Scheme.{u}} {U : Z.Opens} {a : Γ(Z, U)}
    (h : IsUnit a) : IsFreeGenerator (M := unit Z) (U := U) a := by
  obtain ⟨v, rfl⟩ := h
  have he : (v : Γ(Z, U)) • ((1 : Γ(Z, U)) : Γ(unit Z, U)) = (v : Γ(Z, U)) := by
    change (v : Γ(Z, U)) * 1 = _
    exact mul_one _
  rw [← he]
  exact (isFreeGenerator_one U).units_smul v

/-- A free generator of the structure sheaf is a unit. -/
lemma isUnit_of_isFreeGenerator_unit {Z : Scheme.{u}} {U : Z.Opens} {a : Γ(Z, U)}
    (h : IsFreeGenerator (M := unit Z) (U := U) a) : IsUnit a := by
  obtain ⟨r, hr⟩ := h.exists_smul_eq (1 : Γ(Z, U))
  change r * a = 1 at hr
  exact IsUnit.of_mul_eq_one r ((mul_comm a r).trans hr)

include hD hunits in
theorem isIso_componentHom (i : I) : IsIso (D.componentHom w i) := by
  apply isIso_of_local_generators
  intro x
  obtain ⟨U, hx, s, hs⟩ := hunits w (D.π i x)
  refine ⟨D.π i ⁻¹ᵁ U, hx, pullbackSection (D.π i) s,
    (D.isFreeGenerator_of_isUnit _ hD s hs).pullback_unit_app (D.π i), ?_⟩
  rw [D.componentHom_app]
  exact isFreeGenerator_unit_of_isUnit (hs i)

theorem pic_component (i : I) : Scheme.Pic.map (D.π i) (D.pic hD hunits w) = 1 := by
  have := D.isIso_componentHom hD hunits w i
  have e := (D.pic_eq_iff hD hunits (D.pic hD hunits w) w).1 rfl
  obtain ⟨e⟩ := e
  exact Scheme.Pic.eq_iff_nonempty_iso.2 ⟨fromSkeletonToSkeletonIso _ ≪≫
    (pullback (D.π i)).mapIso e ≪≫ asIso (D.componentHom w i) ≪≫ Scheme.Pic.oneIso.symm⟩

/-- Evaluating the pullback of a base function along either branch is restriction on the base. -/
lemma ev_pr (pr : ∀ i, D.C i ⟶ D.T) (hpr : ∀ b e, D.σ b e ≫ pr _ = 𝟙 D.T)
    (b : Bool) (e : E) (a : Γ(D.T, ⊤)) :
    D.ev b e ⊤ ((pr _).appTop a) = a := by
  change D.T.presheaf.map (homOfLE (le_rfl : (⊤ : D.T.Opens) ≤ ⊤)).op
    ((D.σ b e).appTop ((pr _).appTop a)) = a
  rw [Scheme.presheaf_map_id_apply (X := D.T), ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hpr]
  rfl

/-- Rescaling the component frames by units from the base gives a trivial bundle. -/
theorem pic_coboundary (pr : ∀ i, D.C i ⟶ D.T)
    (hpr : ∀ b e, D.σ b e ≫ pr _ = 𝟙 D.T) (a : I → Γ(D.T, ⊤)ˣ) :
    D.pic hD hunits (fun e ↦ a (β true e) / a (β false e)) = 1 := by
  let v : E → Γ(D.T, ⊤)ˣ := fun e ↦ a (β true e) / a (β false e)
  let s : Γ(D.K (D.unitValues v), ⊤) := ⟨fun i ↦ (pr i).appTop (a i).val, fun e ↦ by
    change D.ev true e ⊤ ((pr _).appTop _) = D.tw (D.unitValues v) e ⊤ *
      D.ev false e ⊤ ((pr _).appTop _)
    rw [D.ev_pr pr hpr, D.ev_pr pr hpr, D.tw_top]
    change (a (β true e)).val = (v e).val * (a (β false e)).val
    exact congrArg (fun x : Γ(D.T, ⊤)ˣ ↦ x.val)
      (div_mul_cancel (a (β true e)) (a (β false e))).symm⟩
  have hs := D.isFreeGenerator_of_isUnit _ hD s (fun i ↦ (a i).isUnit.map (pr i).appTop.hom)
  have := isIso_homOfGlobalSection hs
  exact ((D.pic_eq_iff hD hunits 1 v).2
    ⟨Scheme.Pic.oneIso ≪≫ asIso (homOfGlobalSection _ s)⟩).symm

/-- If every unit on each component comes from the base, the trivial Picard class has a
coboundary as its family of branch ratios. -/
theorem exists_coboundary_of_pic_eq_one (pr : ∀ i, D.C i ⟶ D.T)
    (hpr : ∀ b e, D.σ b e ≫ pr _ = 𝟙 D.T)
    (hs : ∀ i, Function.Surjective (Units.map (pr i).appTop.hom.toMonoidHom))
    (hw : D.pic hD hunits w = 1) : ∃ a : I → Γ(D.T, ⊤)ˣ,
      ∀ e, w e = a (β true e) / a (β false e) := by
  obtain ⟨iso⟩ := (D.pic_eq_iff hD hunits 1 w).1 hw.symm
  let s : Γ(D.K (D.unitValues w), ⊤) := (Scheme.Pic.oneIso.symm ≪≫ iso).hom.app ⊤ (1 : Γ(Y, ⊤))
  have hgen : IsFreeGenerator s := (isFreeGenerator_one ⊤).app_hom (Scheme.Pic.oneIso.symm ≪≫ iso)
  have hunit (i : I) : IsUnit (kVal s i) := by
    have := D.isIso_componentHom hD hunits w i
    apply isUnit_of_isFreeGenerator_unit
    rw [← D.componentHom_app]
    exact (hgen.pullback_unit_app (D.π i)).app_hom (asIso (D.componentHom w i))
  choose a ha using fun i ↦ hs i (hunit i).unit
  have ha' (i : I) : (pr i).appTop (a i).val = kVal s i := by
    exact congrArg Units.val (ha i)
  refine ⟨a, fun e ↦ ?_⟩
  have he := kVal_compat s e
  rw [← ha', ← ha', D.ev_pr pr hpr, D.ev_pr pr hpr, D.tw_top] at he
  exact eq_div_iff_mul_eq'.mpr (Units.ext he.symm)

section Trivializations

variable {M : Y.Modules} (φ : ∀ i, (pullback (D.π i)).obj M ≅ unit (D.C i))

private def frameValue {U : Y.Opens} (s : Γ(M, U)) (i : I) : Γ(D.C i, D.π i ⁻¹ᵁ U) :=
  (φ i).hom.app _ (pullbackSection (D.π i) s)

private theorem frameValue_map {U V : Y.Opens} (h : V ≤ U) (s : Γ(M, U)) (i : I) :
    D.frameValue φ (M.presheaf.map (homOfLE h).op s) i =
      (D.C i).presheaf.map (homOfLE ((D.π i).preimage_mono h)).op (D.frameValue φ s i) := by
  unfold frameValue
  rw [pullbackSection_map, Hom.app_presheaf_map]
  rfl

private theorem frameValue_smul {U : Y.Opens} (a : Γ(Y, U)) (s : Γ(M, U)) (i : I) :
    D.frameValue φ (a • s) i = (D.π i).app U a * D.frameValue φ s i := by
  unfold frameValue
  rw [pullbackSection_smul, Hom.app_smul]
  rfl

private theorem isUnit_frameValue {U : Y.Opens} {s : Γ(M, U)} (hs : IsFreeGenerator s) (i : I) :
    IsUnit (D.frameValue φ s i) :=
  isUnit_of_isFreeGenerator_unit ((hs.pullback_unit_app (D.π i)).app_hom (φ i))

private def branchUnit {U : Y.Opens} {s : Γ(M, U)} (hs : IsFreeGenerator s) (b : Bool) (e : E) :
    Γ(D.T, D.N e U)ˣ :=
  ((D.isUnit_frameValue φ hs (β b e)).map (D.ev b e U).hom).unit

private theorem branchUnit_val {U : Y.Opens} {s : Γ(M, U)} (hs : IsFreeGenerator s)
    (b : Bool) (e : E) :
    (D.branchUnit φ hs b e).val = D.ev b e U (D.frameValue φ s (β b e)) := IsUnit.unit_spec _

private theorem branchUnit_map {U V : Y.Opens} (h : V ≤ U) {s : Γ(M, U)}
    (hs : IsFreeGenerator s) (b : Bool) (e : E) :
    Units.map (D.T.presheaf.map (homOfLE (D.N_mono e h)).op).hom.toMonoidHom
      (D.branchUnit φ hs b e) = D.branchUnit φ (hs.map h) b e := by
  apply Units.ext
  simp only [Units.coe_map, branchUnit_val, frameValue_map]
  exact (D.ev_map b e h _).symm

private theorem branchUnit_smul {U : Y.Opens} {s : Γ(M, U)} (hs : IsFreeGenerator s)
    (a : Γ(Y, U)ˣ) (b : Bool) (e : E) :
    D.branchUnit φ (hs.units_smul a) b e =
      Units.map ((D.τ e).app U).hom.toMonoidHom a * D.branchUnit φ hs b e := by
  apply Units.ext
  simp only [Units.val_mul, Units.coe_map, branchUnit_val, frameValue_smul, map_mul]
  exact congrArg (· * _) (D.ev_app b e U a.val)

private def frameRatio {U : Y.Opens} {s : Γ(M, U)} (hs : IsFreeGenerator s) (e : E) :
    Γ(D.T, D.N e U)ˣ :=
  D.branchUnit φ hs true e / D.branchUnit φ hs false e

private theorem frameRatio_map {U V : Y.Opens} (h : V ≤ U) {s : Γ(M, U)}
    (hs : IsFreeGenerator s) (e : E) :
    Units.map (D.T.presheaf.map (homOfLE (D.N_mono e h)).op).hom.toMonoidHom
      (D.frameRatio φ hs e) = D.frameRatio φ (hs.map h) e := by
  rw [frameRatio, map_div, D.branchUnit_map φ h hs true e, D.branchUnit_map φ h hs false e]
  rfl

private theorem frameRatio_eq {U : Y.Opens} {s t : Γ(M, U)}
    (hs : IsFreeGenerator s) (ht : IsFreeGenerator t) (e : E) :
    D.frameRatio φ hs e = D.frameRatio φ ht e := by
  obtain ⟨a, rfl⟩ := hs.exists_unit_smul_eq ht
  change D.frameRatio φ hs e = D.frameRatio φ (hs.units_smul a) e
  simp only [frameRatio, D.branchUnit_smul φ hs a true e, D.branchUnit_smul φ hs a false e,
    mul_div_mul_left_eq_div]

/-- A line bundle equipped with trivializations on the components is obtained from a family
of node units. The ratios of the two trivialized values of a local frame glue on the base. -/
theorem exists_pic_of_component_eq_one (L : Y.Pic)
    (hL : ∀ i, Scheme.Pic.map (D.π i) L = 1) :
    ∃ v : E → Γ(D.T, ⊤)ˣ, L = D.pic hD hunits v := by
  let M := (fromSkeleton Y.Modules).obj L.val
  have : SheafOfModules.IsInvertible.{u,u,u} M := L.isInvertible
  have htriv (i : I) : Nonempty ((pullback (D.π i)).obj M ≅ unit (D.C i)) := by
    obtain ⟨iso⟩ := Scheme.Pic.eq_iff_nonempty_iso.1 (hL i)
    exact ⟨(fromSkeletonToSkeletonIso _).symm ≪≫ iso ≪≫ Scheme.Pic.oneIso⟩
  let φ (i : I) := (htriv i).some
  have hex (y : Y) : ∃ U : Y.Opens, y ∈ U ∧ ∃ s : Γ(M, U), IsFreeGenerator s := by
    obtain ⟨U, hy, _, s, hs⟩ :=
      exists_isFreeGenerator M (show y ∈ (⊤ : Y.Opens) from trivial)
    exact ⟨U.1, hy, s, hs⟩
  choose U hU s hs using hex
  have hcov : iSup U = ⊤ := top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hU y⟩
  let r (e : E) (y : Y) := D.frameRatio φ (hs y) e
  have hr (e : E) : ∃ v : Γ(D.T, ⊤)ˣ, ∀ y, D.T.presheaf.map (homOfLE le_top).op v.val =
      (r e y).val := by
    have hcomp : TopCat.Presheaf.IsCompatible D.T.presheaf (fun y ↦ D.N e (U y))
        (fun y ↦ (r e y).val) := by
      intro y z
      have h := (D.frameRatio_map φ (inf_le_left (a := U y) (b := U z)) (hs y) e).trans
        ((D.frameRatio_eq φ ((hs y).map inf_le_left) ((hs z).map inf_le_right) e).trans
          (D.frameRatio_map φ inf_le_right (hs z) e).symm)
      exact congrArg Units.val h
    have hcov' : (⊤ : D.T.Opens) ≤ iSup (fun y ↦ D.N e (U y)) := by
      change (D.τ e) ⁻¹ᵁ ⊤ ≤ _
      rw [← (D.τ e).preimage_iSup U, hcov]
    obtain ⟨a, ha, _⟩ := D.T.sheaf.existsUnique_gluing' _ ⊤ (fun _ ↦ homOfLE le_top)
      hcov' (fun y ↦ (r e y).val) hcomp
    change Γ(D.T, ⊤) at a
    change ∀ y, D.T.presheaf.map (homOfLE le_top : D.N e (U y) ⟶ ⊤).op a = (r e y).val at ha
    have hau : IsUnit a := by
      apply D.T.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ
      intro t ht
      obtain ⟨y, hy⟩ := Opens.mem_iSup.mp (hcov' ht)
      change IsUnit (D.T.presheaf.germ ⊤ t ht a)
      rw [← D.T.presheaf.germ_res_apply (homOfLE le_top) t hy a, ha y]
      exact (r e y).isUnit.map (D.T.presheaf.germ _ t hy).hom
    exact ⟨hau.unit, fun y ↦ congrArg _ hau.unit_spec |>.trans (ha y)⟩
  choose v hv using hr
  let t (y : Y) : Γ(D.K (D.unitValues v), U y) := ⟨D.frameValue φ (s y), fun e ↦ by
    have he := div_mul_cancel (D.branchUnit φ (hs y) true e) (D.branchUnit φ (hs y) false e)
    change D.ev true e _ (D.frameValue φ (s y) _) = D.tw (D.unitValues v) e _ *
      D.ev false e _ (D.frameValue φ (s y) _)
    rw [tw, hv e y]
    exact ((D.branchUnit_val φ (hs y) true e).symm.trans (congrArg Units.val he).symm).trans
      (congrArg ((r e y).val * ·) (D.branchUnit_val φ (hs y) false e))⟩
  have ht (y : Y) : IsFreeGenerator (t y) :=
    D.isFreeGenerator_of_isUnit _ hD _ (D.isUnit_frameValue φ (hs y))
  refine ⟨v, (D.pic_eq_iff hD hunits L v).2 ⟨isoOfIsFreeGenerator hcov hs ht ?_⟩⟩
  intro y z W hy hz a b hab
  apply kVal_ext
  intro i
  simp only [kVal_smul, kVal_map]
  change (D.π i).app W a * (D.C i).presheaf.map _ (D.frameValue φ (s y) i) =
    (D.π i).app W b * (D.C i).presheaf.map _ (D.frameValue φ (s z) i)
  rw [← D.frameValue_map φ hy, ← D.frameValue_map φ hz,
    ← D.frameValue_smul, ← D.frameValue_smul, hab]

end Trivializations

end Langlands.AbelianScheme.Pinching
