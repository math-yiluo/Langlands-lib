import Langlands.AlgebraicGeometry.CoherentSheaves.GeometricDescent
import Langlands.AlgebraicGeometry.Picard.LineBundleStackBase

/-! # The ordinary-module dictionary for categorical geometric descent -/

noncomputable section

universe u

open CategoryTheory Opposite Bicategory Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Langlands.Scheme.Modules Langlands.Scheme.Modules.LineBundleFlatDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.CoherentSheaves.ModuleDescentDictionary

/-- The core of the actual ordinary module pseudofunctor on schemes. -/
def pseudofunctor : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat :=
  corePseudofunctor (Scheme.Modules.pseudofunctor.comp Adj.forget₁)

abbrev mod {X : Scheme.{u}} (M : pseudofunctor.obj (.mk (op X))) : X.Modules := M.of

abbrev modHom {X : Scheme.{u}} {M N : pseudofunctor.obj (.mk (op X))} (a : M ⟶ N) :
    mod M ⟶ mod N := a.iso.hom

@[simp]
lemma modHom_id {X : Scheme.{u}} (M : pseudofunctor.obj (.mk (op X))) :
    modHom (𝟙 M) = 𝟙 (mod M) := rfl

@[simp]
lemma modHom_comp {X : Scheme.{u}} {M N P : pseudofunctor.obj (.mk (op X))}
    (a : M ⟶ N) (b : N ⟶ P) : modHom (a ≫ b) = modHom a ≫ modHom b := rfl

@[simp]
lemma modHom_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : pseudofunctor.obj (.mk (op Y))} (a : M ⟶ N) :
    modHom ((pseudofunctor.map f.op.toLoc).toFunctor.map a) =
      (Scheme.Modules.pullback f).map (modHom a) := rfl

lemma modHom_mapComp'_hom {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    (gf : X ⟶ Z) (h : g ≫ f = gf)
    (hp : f.op.toLoc ≫ g.op.toLoc = gf.op.toLoc)
    (M : pseudofunctor.obj (.mk (op Z))) :
    modHom ((pseudofunctor.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc hp).hom.toNatTrans.app M) =
      (compIso g f gf h (mod M)).inv := by
  subst h
  rw [compIso_rfl]
  simp [Pseudofunctor.mapComp', pseudofunctor, corePseudofunctor,
    Scheme.Modules.pseudofunctor]

lemma modHom_mapComp'_inv {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    (gf : X ⟶ Z) (h : g ≫ f = gf)
    (hp : f.op.toLoc ≫ g.op.toLoc = gf.op.toLoc)
    (M : pseudofunctor.obj (.mk (op Z))) :
    modHom ((pseudofunctor.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc hp).inv.toNatTrans.app M) =
      (compIso g f gf h (mod M)).hom := by
  subst h
  rw [compIso_rfl]
  simp [Pseudofunctor.mapComp', pseudofunctor, corePseudofunctor,
    Scheme.Modules.pseudofunctor]

private lemma toLoc_comp {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) : b.op.toLoc ≫ a.op.toLoc = c.op.toLoc := by
  subst h
  rfl

private lemma functor_map_pullHom
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    {Y X₁ X₂ Y' : Scheme.{u}} (H : F.obj (.mk (op Y')) ⥤ Y'.Modules)
    {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (a : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    H.map (pullHom a g gf₁ gf₂ h₁ h₂) =
      H.map ((F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (toLoc_comp h₁)).hom.toNatTrans.app M₁) ≫
        H.map ((F.map g.op.toLoc).toFunctor.map a) ≫
          H.map ((F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc (toLoc_comp h₂)).inv.toNatTrans.app M₂) := by
  simp only [pullHom, Functor.map_comp]

lemma modHom_pullHom {Y X₁ X₂ Y' : Scheme.{u}}
    {M₁ : pseudofunctor.obj (.mk (op X₁))} {M₂ : pseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (a : (pseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (pseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    modHom (pullHom a g gf₁ gf₂ h₁ h₂) = tr g h₁ h₂ (modHom a) := by
  have h := functor_map_pullHom (Core.inclusion Y'.Modules) a g gf₁ gf₂ h₁ h₂
  refine h.trans ?_
  exact congrArg₂ (· ≫ ·) (modHom_mapComp'_hom g f₁ gf₁ h₁ (toLoc_comp h₁) M₁)
    (congrArg₂ (· ≫ ·) (modHom_map g a)
      (modHom_mapComp'_inv g f₂ gf₂ h₂ (toLoc_comp h₂) M₂))

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

lemma hom_congr (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    {Z : Scheme.{u}} {q q' : Z ⟶ Y} (hq : q = q')
    (a b : Z ⟶ X) (ha : a ≫ p = q) (hb : b ≫ p = q) :
    D.hom q (i₁ := ()) (i₂ := ()) a b ha hb =
      D.hom q' (i₁ := ()) (i₂ := ()) a b (ha.trans hq) (hb.trans hq) := by
  subst hq
  rfl

/-- Full categorical descent data give an all-scheme-test geometric datum on the
actual ordinary module of the cover object. -/
def datum (D : pseudofunctor.DescentData (fun _ : Unit ↦ p)) :
    Datum p (mod (D.obj ())) where
  θ U a b h := (D.hom (a ≫ p) (i₁ := ()) (i₂ := ()) a b rfl h.symm).iso
  nat U V k a b h h' := by
    have h₂ := congrArg modHom (D.pullHom_hom k (a ≫ p) ((k ≫ a) ≫ p) (by simp)
      (i₁ := ()) (i₂ := ()) a b rfl h.symm (k ≫ a) (k ≫ b) rfl rfl)
    rw [modHom_pullHom] at h₂
    change modHom _ = _
    rw [← h₂, tr, compIso_rfl, compIso_rfl]
    rfl
  coc U a b c h h' h'' := by
    change modHom _ ≫ modHom _ = modHom _
    rw [← modHom_comp, hom_congr p D h.symm b c rfl h'.symm, D.hom_comp]


private lemma functor_map_toDescentData_obj_hom
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    {B : Scheme.{u}} {ι : Type*} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ B) (M : F.obj (.mk (op B))) {V : Scheme.{u}}
    (H : F.obj (.mk (op V)) ⥤ V.Modules) (q : V ⟶ B) {i₁ i₂ : ι}
    (f₁ : V ⟶ Z i₁) (f₂ : V ⟶ Z i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    H.map (((F.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂) =
      H.map ((F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc (toLoc_comp hf₁)).inv.toNatTrans.app M) ≫
        H.map ((F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
          (toLoc_comp hf₂)).hom.toNatTrans.app M) := by
  change H.map ((Pseudofunctor.DescentData.ofObj (f := f) M).hom q f₁ f₂ hf₁ hf₂) = _
  simp only [Pseudofunctor.DescentData.ofObj_hom, Functor.map_comp]

lemma modHom_toDescentData_obj_hom {B : Scheme.{u}} {ι : Type*} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ B) (M : pseudofunctor.obj (.mk (op B)))
    {V : Scheme.{u}} (q : V ⟶ B) {i₁ i₂ : ι}
    (f₁ : V ⟶ Z i₁) (f₂ : V ⟶ Z i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    modHom (((pseudofunctor.toDescentData f).obj M).hom q f₁ f₂ hf₁ hf₂) =
      (compIso f₁ (f i₁) q hf₁ (mod M)).hom ≫
        (compIso f₂ (f i₂) q hf₂ (mod M)).inv := by
  have h := functor_map_toDescentData_obj_hom f M (Core.inclusion V.Modules) q f₁ f₂ hf₁ hf₂
  refine h.trans ?_
  exact congrArg₂ (· ≫ ·) (modHom_mapComp'_inv f₁ (f i₁) q hf₁ (toLoc_comp hf₁) M)
    (modHom_mapComp'_hom f₂ (f i₂) q hf₂ (toLoc_comp hf₂) M)

lemma datum_θ_hom (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    {V : Scheme.{u}} (a b : V ⟶ X) (h : a ≫ p = b ≫ p) :
    ((datum p D).θ V a b h).hom =
      modHom (D.hom (a ≫ p) (i₁ := ()) (i₂ := ()) a b rfl h.symm) := rfl

/-- Naturality and the cocycle law give compatibility for the component at the cover. -/
private lemma str_component_compat {F₀ : X.Modules} {A : Datum p F₀}
    (M : Y.Modules) (S : Str A (𝟙 Y) M) (hs₀ : p ≫ 𝟙 Y = 𝟙 X ≫ p)
    {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f₁ f₂ : Y' ⟶ X) (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q) :
    let E := S.γ X (𝟙 X) p hs₀ ≪≫ (Scheme.Modules.pullbackId X).app F₀
    (Scheme.Modules.pullback f₁).map E.hom ≫ (A.θ Y' f₁ f₂ (hf₁.trans hf₂.symm)).hom =
      (compIso f₁ p q hf₁ M).hom ≫ (compIso f₂ p q hf₂ M).inv ≫
        (Scheme.Modules.pullback f₂).map E.hom := by
  let γ₀ := S.γ X (𝟙 X) p hs₀
  have n (f' : Y' ⟶ X) (hf' : f' ≫ p = q) :
      (Scheme.Modules.pullback f').map γ₀.hom =
        (compIso f' p q hf' M).hom ≫
          (S.γ Y' f' q (by rw [Category.comp_id, hf'])).hom ≫
          (compIso f' (𝟙 X) f' (Category.comp_id f') F₀).inv := by
    rw [S.nat X Y' f' (𝟙 X) p hs₀ f' q (by rw [Category.comp_id, hf'])
      (Category.comp_id f') hf', tr]
    simp
    rfl
  dsimp only
  simp only [Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  change (Scheme.Modules.pullback f₁).map γ₀.hom ≫ _ = _
  rw [n f₁ hf₁, n f₂ hf₂, Picard.map_pullbackId_hom_app, Picard.map_pullbackId_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [S.coc Y' f₁ f₂ q (by rw [Category.comp_id, hf₁])
    (by rw [Category.comp_id, hf₂]) (hf₁.trans hf₂.symm)]

private lemma descent_component_compat (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    (M : Y.Modules) (E : (Scheme.Modules.pullback p).obj M ≅ mod (D.obj ()))
    {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f₁ f₂ : Y' ⟶ X) (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q)
    (h : (Scheme.Modules.pullback f₁).map E.hom ≫ ((datum p D).θ Y' f₁ f₂ (hf₁.trans hf₂.symm)).hom =
      (compIso f₁ p q hf₁ M).hom ≫ (compIso f₂ p q hf₂ M).inv ≫
        (Scheme.Modules.pullback f₂).map E.hom) :
    (pseudofunctor.map f₁.op.toLoc).toFunctor.map (Core.isoMk E).hom ≫
        D.hom q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
      ((pseudofunctor.toDescentData (fun _ : Unit ↦ p)).obj ⟨M⟩).hom q (i₁ := ()) (i₂ := ())
        f₁ f₂ hf₁ hf₂ ≫ (pseudofunctor.map f₂.op.toLoc).toFunctor.map (Core.isoMk E).hom := by
  apply Core.hom_ext
  change modHom _ = modHom _
  rw [modHom_comp, modHom_comp, modHom_map, modHom_map,
    modHom_toDescentData_obj_hom (fun _ : Unit ↦ p) ⟨M⟩ q f₁ f₂ hf₁ hf₂,
    hom_congr p D hf₁.symm f₁ f₂ hf₁ hf₂,
    ← datum_θ_hom p D f₁ f₂ (hf₁.trans hf₂.symm)]
  exact h.trans (Category.assoc _ _ _).symm

/-- A compatible isomorphism at the unique member of a singleton family gives an
isomorphism of descent data. -/
private def singletonIsoMk
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    {D₁ D₂ : F.DescentData (fun _ : Unit ↦ p)} (e : D₁.obj () ≅ D₂.obj ())
    (comm : ∀ ⦃W : Scheme.{u}⦄ (q : W ⟶ Y) (a b : W ⟶ X)
        (ha : a ≫ p = q) (hb : b ≫ p = q),
      (F.map a.op.toLoc).toFunctor.map e.hom ≫ D₂.hom q (i₁ := ()) (i₂ := ()) a b ha hb =
        D₁.hom q (i₁ := ()) (i₂ := ()) a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map e.hom) : D₁ ≅ D₂ := by
  refine Pseudofunctor.DescentData.isoMk (fun _ ↦ e) ?_
  rintro W q ⟨⟩ ⟨⟩ a b ha hb
  exact comm q a b ha hb

private def descentIsoOfComponent (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    (M : Y.Modules) (E : (Scheme.Modules.pullback p).obj M ≅ mod (D.obj ()))
    (h : ∀ {Y' : Scheme.{u}} (q : Y' ⟶ Y) (f₁ f₂ : Y' ⟶ X)
        (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      (Scheme.Modules.pullback f₁).map E.hom ≫ ((datum p D).θ Y' f₁ f₂ (hf₁.trans hf₂.symm)).hom =
        (compIso f₁ p q hf₁ M).hom ≫ (compIso f₂ p q hf₂ M).inv ≫
          (Scheme.Modules.pullback f₂).map E.hom) :
    (pseudofunctor.toDescentData (fun _ : Unit ↦ p)).obj ⟨M⟩ ≅ D := by
  refine singletonIsoMk p (D₁ := (pseudofunctor.toDescentData (fun _ : Unit ↦ p)).obj ⟨M⟩)
    (D₂ := D) (Core.isoMk E) ?_
  intro Y' q f₁ f₂ hf₁ hf₂
  exact descent_component_compat p D M E q f₁ f₂ hf₁ hf₂ (h q f₁ f₂ hf₁ hf₂)

/-- An effective geometric structure gives an isomorphism to the full categorical
singleton descent datum, with compatibility on every scheme test. -/
def effectiveIso (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    (M : Y.Modules) (S : Str (datum p D) (𝟙 Y) M) :
    (pseudofunctor.toDescentData (fun _ : Unit ↦ p)).obj ⟨M⟩ ≅ D := by
  let F₀ := mod (D.obj ())
  have hs₀ : p ≫ 𝟙 Y = 𝟙 X ≫ p := by simp
  let γ₀ := S.γ X (𝟙 X) p hs₀
  let E : (Scheme.Modules.pullback p).obj M ≅ F₀ :=
    γ₀ ≪≫ (Scheme.Modules.pullbackId X).app F₀
  exact descentIsoOfComponent p D M E
    (fun q f₁ f₂ hf₁ hf₂ ↦ str_component_compat p M S hs₀ q f₁ f₂ hf₁ hf₂)

/-- Quasi-coherent categorical singleton data along an affine flat surjection
are effective in the core of actual ordinary modules. -/
lemma exists_effective [IsAffineHom p] [Flat p] [Surjective p]
    (D : pseudofunctor.DescentData (fun _ : Unit ↦ p))
    [(mod (D.obj ())).IsQuasicoherent] :
    ∃ M : Y.Modules, M.IsQuasicoherent ∧
      Nonempty ((pseudofunctor.toDescentData (fun _ : Unit ↦ p)).obj ⟨M⟩ ≅ D) := by
  obtain ⟨M, hM, ⟨S⟩⟩ := Modules.GeometricQuasicoherentDescent.exists_str (datum p D) (𝟙 Y)
  exact ⟨M, hM, ⟨effectiveIso p D M S⟩⟩

end Langlands.AlgebraicGeometry.CoherentSheaves.ModuleDescentDictionary
