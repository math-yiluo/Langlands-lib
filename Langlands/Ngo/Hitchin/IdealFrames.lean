import Langlands.Ngo.Hitchin.GmFrameProduct
import Langlands.GroupScheme.TorsorModification
import Langlands.Ngo.Hitchin.CartierPointGeneration
import Langlands.AlgebraicGeometry.Modules.TensorLocalUnitFactorizationProof
import WeilConjectures.AlgebraicGeometry.Modules.PullbackFreeGenerator
import WeilConjectures.AlgebraicGeometry.Modules.HomSection

/-! # Frames of invertible ideals with prescribed local equations -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.SchemeModule Langlands.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj AlgebraicGeometry.Scheme.Modules

namespace Langlands.Ngo.Hitchin.Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible)

local notation "pb" => Scheme.Modules.pullback

/-- The line given by the ideal itself. -/
def idealLine (hI : I.IsInvertible) : PicardGroupoid X :=
  Core.mk ⟨I.toModules, fun x => by
    obtain ⟨U, hx, ⟨e⟩⟩ := hI.isInvertible_toModules.1 x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app I.toModules ≪≫ e⟩⟩⟩

lemma idealLine_class : (idealLine hI).of.classOf = idealClass hI :=
  (classOf_eq_iff X _ _).mpr ⟨Iso.refl _⟩

include hI in
private lemma pullback_ideal (g : Y ⟶ X) (hg : (I.comap g).IsInvertible) :
    ∃ e : (pb g).obj I.toModules ≅ (I.comap g).toModules,
      e.hom ≫ (I.comap g).toModulesι = I.pullbackToModulesι g := by
  let φ : (pb g).obj I.toModules ⟶ (I.comap g).toModules :=
    kernel.lift _ (I.pullbackToModulesι g) (I.pullbackToModulesι_comp_toPushforwardSubscheme g)
  have hφ : φ ≫ (I.comap g).toModulesι = I.pullbackToModulesι g := kernel.lift_ι _ _ _
  suffices IsIso φ from ⟨asIso φ, hφ⟩
  apply Scheme.Modules.isIso_of_isFreeGenerator
  intro y
  obtain ⟨U, hy, a, _, ha⟩ := hI (g y)
  obtain ⟨s, hs⟩ := I.exists_toModulesι_app_eq (ha ▸ Ideal.mem_span_singleton_self a)
  have hf := hI.isFreeGenerator s fun V h => by
    rw [hs, ← I.map_ideal h, ha, Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨g ⁻¹ᵁ U.1, _, hy, hf.pullback_unit_app g, hg.isFreeGenerator _ ?_⟩
  intro V h
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hφ,
    I.pullbackToModulesι_app_unit, hs, I.ideal_comap_appLE g U V h, ha, Ideal.map_span,
    Set.image_singleton]
  rfl

include hI in
private lemma principal (t : Γ(X, ⊤)) (ht : I = .ofIdealTop (Ideal.span {t})) :
    ∃ e : Scheme.Modules.unit X ≅ I.toModules, e.hom ≫ I.toModulesι = t • 𝟙 _ := by
  have hv : I.subschemeι.appTop t = 0 := by
    subst I
    exact X.zeroLocusSubschemeι_appTop (Set.mem_singleton t)
  obtain ⟨s, hs⟩ := (I.range_toModulesι_app_eq ⊤).ge hv
  have hf := hI.isFreeGenerator s fun V h => by
    rw [hs, ht, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  let φ : Scheme.Modules.unit X ⟶ I.toModules := sectionHom I.toModules s
  have hφ : φ.app ⊤ (1 : Γ(X, ⊤)) = s := sectionHom_app_top_one _ _
  have : IsIso φ := Scheme.Modules.isIso_of_isFreeGenerator φ fun x =>
    ⟨⊤, _, trivial, Scheme.Modules.isFreeGenerator_one ⊤, by rw [hφ]; exact hf⟩
  refine ⟨asIso φ, Scheme.Modules.unit_hom_ext ?_⟩
  change (φ ≫ I.toModulesι).app ⊤ _ = _
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hφ, hs]
  simp
  change t = X.presheaf.map (𝟙 (⊤ : X.Opens)).op t
  rw [op_id, X.presheaf.map_id]
  rfl

include hI in
private lemma equation_iso (g : Y ⟶ X) (hg : (I.comap g).IsInvertible) (t : Γ(Y, ⊤))
    (ht : I.comap g = .ofIdealTop (Ideal.span {t})) :
    ∃ e : (pb g).obj (Scheme.Modules.unit X) ≅ (pb g).obj I.toModules,
      e.hom ≫ (pb g).map I.toModulesι = t • 𝟙 _ := by
  obtain ⟨a, ha⟩ := pullback_ideal hI g hg
  obtain ⟨b, hb⟩ := principal hg t ht
  let c := Scheme.Modules.pullbackObjUnitIso g
  refine ⟨c ≪≫ b ≪≫ a.symm, ?_⟩
  apply (cancel_mono c.hom).mp
  rw [Category.assoc]
  change (c.hom ≫ b.hom ≫ a.inv) ≫ (pb g).map I.toModulesι ≫ c.hom = _
  change (c.hom ≫ b.hom ≫ a.inv) ≫ I.pullbackToModulesι g = _
  rw [← ha, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hb, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]

private def hasValue {Y : Scheme.{u}} (p : Y ⟶ X) {L : PicardGroupoid X}
    (j : L.of.obj ⟶ Scheme.Modules.unit X) (r : Γ(Y, ⊤))
    (v : (PicardGroupoid.pullback p).obj (Core.mk (LineBundle.trivial X)) ⟶
      (PicardGroupoid.pullback p).obj L) : Prop :=
  v.iso.hom.hom ≫ (pb p).map j = r • 𝟙 _

variable (E : GmFrameEquivalence.{u})

/-- A frame of the ideal whose generator maps to `t` under the inclusion. -/
def PresentsEquation (T : Over X) (s : T ⟶ ((E.equiv X).functor.obj (idealLine hI)).X)
    (t : Γ(T.left, ⊤)) : Prop :=
  hasValue T.hom (L := idealLine hI) I.toModulesι t (E.frame (idealLine hI) T s)

lemma exists_frame (T : Over X) (hT : (I.comap T.hom).IsInvertible) (t : Γ(T.left, ⊤))
    (ht : I.comap T.hom = .ofIdealTop (Ideal.span {t})) :
    ∃ s, PresentsEquation hI E T s t := by
  obtain ⟨e, he⟩ := equation_iso hI T.hom hT t ht
  refine ⟨(E.frame (idealLine hI) T).symm ⟨ObjectProperty.isoMk _ e⟩, ?_⟩
  rw [PresentsEquation, Equiv.apply_symm_apply]
  exact he

variable {hI E} {T S : Over X} {s : T ⟶ ((E.equiv X).functor.obj (idealLine hI)).X}
    {t : Γ(T.left, ⊤)}

private lemma pull_scalar {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (r : Γ(Y, ⊤))
    {M N : X.Modules} (j : N ⟶ M) (v : (pb f).obj M ⟶ (pb f).obj N)
    (hv : v ≫ (pb f).map j = r • 𝟙 _) :
    ((Scheme.Modules.pullbackComp g f).inv.app M ≫ (pb g).map v ≫
      (Scheme.Modules.pullbackComp g f).hom.app N) ≫ (pb (g ≫ f)).map j =
        g.appTop r • 𝟙 _ := by
  rw [Category.assoc, Category.assoc, ← (Scheme.Modules.pullbackComp g f).hom.naturality j,
    Functor.comp_map, ← Category.assoc ((pb g).map _), ← Functor.map_comp, hv,
    pullback_map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Iso.inv_hom_id_app]

open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat in
private lemma pull_equation {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (p : Z ⟶ X)
    (h : g ≫ f = p) (r : Γ(Y, ⊤)) {L : PicardGroupoid X}
    (j : L.of.obj ⟶ Scheme.Modules.unit X)
    (v : (PicardGroupoid.pullback f).obj (Core.mk (LineBundle.trivial X)) ⟶
      (PicardGroupoid.pullback f).obj L)
    (hv : hasValue f (L := L) j r v) :
    hasValue p (L := L) j (g.appTop r) (pullHom (F := PicardGroupoid.pseudofunctor) v g p p h h) := by
  subst p
  exact pull_scalar f g r j v.iso.hom.hom hv

private lemma presheaf_equation {L : PicardGroupoid X} (j : L.of.obj ⟶ Scheme.Modules.unit X)
    (a : S ⟶ T) (v : (PicardGroupoid.pullback T.hom).obj (Core.mk (LineBundle.trivial X)) ⟶
      (PicardGroupoid.pullback T.hom).obj L)
    (hv : hasValue T.hom (L := L) j t v) :
    hasValue S.hom (L := L) j (a.left.appTop t)
      ((PicardGroupoid.pseudofunctor.presheafHom (Core.mk (LineBundle.trivial X)) L).map a.op v) :=
  pull_equation (L := L) T.hom a.left S.hom (Over.w a) t j v hv

lemma PresentsEquation.restrict (hs : PresentsEquation hI E T s t) (a : S ⟶ T) :
    PresentsEquation hI E S (a ≫ s) (a.left.appTop t) := by
  unfold PresentsEquation
  rw [E.restrict]
  exact presheaf_equation (L := idealLine hI) (t := t) I.toModulesι a (E.frame (idealLine hI) T s) hs

lemma PresentsEquation.smul (hs : PresentsEquation hI E T s t) (g : T ⟶ (Gm X).X) :
    PresentsEquation hI E T (g • s) ((Gm.pointsEquiv X T g : Γ(T.left, ⊤)) * t) := by
  unfold PresentsEquation hasValue at *
  rw [E.scalar]
  change (((Gm.pointsEquiv X T g : Γ(T.left, ⊤)) • 𝟙 _) ≫ (E.frame (idealLine hI) T s).iso.hom.hom) ≫ _ = _
  rw [Category.assoc, hs, Linear.smul_comp]
  erw [Category.id_comp, smul_smul]

lemma PresentsEquation.unique (hs : PresentsEquation hI E T s t)
    {s' : T ⟶ ((E.equiv X).functor.obj (idealLine hI)).X}
    (hs' : PresentsEquation hI E T s' t) (hT : (I.comap T.hom).IsInvertible) : s = s' := by
  obtain ⟨e, he⟩ := pullback_ideal hI T.hom hT
  have : Mono (I.pullbackToModulesι T.hom) := by rw [← he]; infer_instance
  apply (E.frame (idealLine hI) T).injective
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply (cancel_mono (I.pullbackToModulesι T.hom)).mp
  unfold Scheme.IdealSheafData.pullbackToModulesι
  unfold PresentsEquation hasValue at hs hs'
  rw [← Category.assoc, ← Category.assoc, hs, hs']

/-- The torsor of frames of an ideal has the transition given by a local
equation, in the convention that the second frame is the translate of the first. -/
theorem ideal_modification (hI : I.IsInvertible) (E : GmFrameEquivalence.{u})
    {U D K : Over X} (i : K ⟶ U) (j : K ⟶ D)
    (hU : I.comap U.hom = ⊤) (hD : (I.comap D.hom).IsInvertible)
    (t : Γ(D.left, ⊤)) (ht : I.comap D.hom = .ofIdealTop (Ideal.span {t}))
    (g : K ⟶ (Gm X).X) (hg : (Gm.pointsEquiv X K g : Γ(K.left, ⊤)) = j.left.appTop t) :
    IsModification i j g ((E.equiv X).functor.obj (idealLine hI)) := by
  have hu : (I.comap U.hom).IsInvertible := by rw [hU]; exact Scheme.IdealSheafData.isInvertible_top
  have hu' : I.comap U.hom = .ofIdealTop (Ideal.span {1}) := by
    rw [hU, Ideal.span_singleton_one]
    ext V : 2
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]
    rfl
  obtain ⟨s, hs⟩ := exists_frame hI E U hu 1 hu'
  obtain ⟨r, hr⟩ := exists_frame hI E D hD t ht
  refine ⟨s, r, (hr.restrict j).unique ?_ ?_⟩
  · simpa only [hg, map_one, mul_one] using (hs.restrict i).smul g
  · rw [← Over.w i, Scheme.IdealSheafData.comap_comp, hU]
    simpa using (Scheme.IdealSheafData.isInvertible_top (X := K.left))

end Langlands.Ngo.Hitchin.Multidegree
