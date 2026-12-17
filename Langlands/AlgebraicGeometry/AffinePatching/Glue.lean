import Langlands.AlgebraicGeometry.AffinePatching.Local
import Langlands.CommutativeAlgebra.BeauvilleLaszlo.Square

/-! # Gluing affine schemes by matching sections -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AffineZariskiSite
open Langlands.CommutativeAlgebra.BeauvilleLaszlo

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffinePatching

variable {S : Scheme.{u}} {X Y Z P T : Over S}

/-- Sections on the resulting scheme are pairs of sections agreeing on the overlap. -/
def IsGluing (a : Z ⟶ X) (b : Z ⟶ Y) (p : X ⟶ P) (q : Y ⟶ P) : Prop :=
  IsPullback (comap p) (comap q) (comap a) (comap b)

variable {a : Z ⟶ X} {b : Z ⟶ Y} {p : X ⟶ P} {q : Y ⟶ P}

lemma IsGluing.app (h : IsGluing a b p q) (U : S.AffineZariskiSite) :
    IsPullback ((comap p).app (op U)) ((comap q).app (op U))
      ((comap a).app (op U)) ((comap b).app (op U)) :=
  IsPullback.map ((evaluation _ _).obj (op U)) h

private lemma flat_restrict {U V : S.AffineZariskiSiteᵒᵖ} (j : U ⟶ V) :
    (((toOpensFunctor S).op ⋙ S.presheaf).map j).hom.Flat := by
  have h := Scheme.Hom.flat_appLE (𝟙 S) U.unop.2 V.unop.2 (toOpens_mono j.unop.le)
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at h
  exact h

private lemma coequifibered_pullback [IsAffineHom X.hom] [IsAffineHom Y.hom] [IsAffineHom Z.hom]
    {F : S.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}} (f : F ⟶ coord X) (g : F ⟶ coord Y)
    (H : IsPullback f g (comap a) (comap b))
    (α : (toOpensFunctor S).op ⋙ S.presheaf ⟶ F) (hf : α ≫ f = scalar X)
    (hg : α ≫ g = scalar Y) : α.Coequifibered := by
  intro U V j
  exact pushout_pullbacks _ (flat_restrict j)
    (α.app U) ((scalar X).app U) ((scalar Y).app U) ((scalar Z).app U)
    (α.app V) ((scalar X).app V) ((scalar Y).app V) ((scalar Z).app V)
    (H.map ((evaluation _ _).obj U)) (H.map ((evaluation _ _).obj V))
    (NatTrans.congr_app hf U) (NatTrans.congr_app hg U)
    (NatTrans.congr_app (scalar_comap a) U) (NatTrans.congr_app (scalar_comap b) U)
    (NatTrans.congr_app hf V) (NatTrans.congr_app hg V)
    (NatTrans.congr_app (scalar_comap a) V) (NatTrans.congr_app (scalar_comap b) V)
    _ _ _ _ (α.naturality j).symm (coequifibered_scalar X j) (coequifibered_scalar Y j)
    (coequifibered_scalar Z j) (f.naturality j).symm (g.naturality j).symm
    ((comap a).naturality j).symm ((comap b).naturality j).symm

variable [IsAffineHom X.hom] [IsAffineHom Y.hom] [IsAffineHom Z.hom]

lemma exists_gluing (a : Z ⟶ X) (b : Z ⟶ Y) :
    ∃ (P : Over S) (p : X ⟶ P) (q : Y ⟶ P), IsAffineHom P.hom ∧ IsGluing a b p q := by
  let f := pullback.fst (comap a) (comap b)
  let g := pullback.snd (comap a) (comap b)
  have H : IsPullback f g (comap a) (comap b) := .of_hasPullback _ _
  let α := H.lift (scalar X) (scalar Y) (by simp)
  have hf : α ≫ f = scalar X := H.lift_fst _ _ _
  have hg : α ≫ g = scalar Y := H.lift_snd _ _ _
  obtain ⟨P, hP, e, he⟩ := realize (coequifibered_pullback f g H α hf hg)
  obtain ⟨p, hp⟩ := exists_comap (e.hom ≫ f) (by rw [← Category.assoc, he, hf])
  obtain ⟨q, hq⟩ := exists_comap (e.hom ≫ g) (by rw [← Category.assoc, he, hg])
  refine ⟨P, p, q, hP, ?_⟩
  unfold IsGluing
  rw [hp, hq]
  exact H.of_iso e.symm (.refl _) (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)

variable [IsAffineHom P.hom]

omit [IsAffineHom X.hom] [IsAffineHom Y.hom] in
lemma IsGluing.w (h : IsGluing a b p q) : a ≫ p = b ≫ q := by
  apply comap_injective
  rw [comap_comp, comap_comp]
  unfold IsGluing at h
  exact h.w

omit [IsAffineHom Z.hom] in
lemma IsGluing.desc [IsAffineHom T.hom] (h : IsGluing a b p q)
    (f : X ⟶ T) (g : Y ⟶ T) (w : a ≫ f = b ≫ g) : ∃! r : P ⟶ T, p ≫ r = f ∧ q ≫ r = g := by
  unfold IsGluing at h
  have hw : comap f ≫ comap a = comap g ≫ comap b := by rw [← comap_comp, ← comap_comp, w]
  let φ := h.lift (comap f) (comap g) hw
  have hf : φ ≫ comap p = comap f := h.lift_fst _ _ _
  have hg : φ ≫ comap q = comap g := h.lift_snd _ _ _
  obtain ⟨r, hr⟩ := exists_comap φ (by apply h.hom_ext <;> simp [hf, hg])
  refine ⟨r, ⟨comap_injective (by rw [comap_comp, hr, hf]),
    comap_injective (by rw [comap_comp, hr, hg])⟩, ?_⟩
  rintro s ⟨hs, ht⟩
  apply comap_injective
  rw [hr]
  exact h.hom_ext (by rw [hf, ← comap_comp, hs]) (by rw [hg, ← comap_comp, ht])

lemma isGluing_of_local {C : S.AffineZariskiSite → Prop} (hC : Covers C)
    (w : a ≫ p = b ≫ q) (h : ∀ U, C U → IsPullback ((comap p).app (op U))
      ((comap q).app (op U)) ((comap a).app (op U)) ((comap b).app (op U))) :
    IsGluing a b p q := by
  obtain ⟨R, r, s, hR, H⟩ := exists_gluing a b
  obtain ⟨c, ⟨hr, hs⟩, -⟩ := H.desc p q w
  have : IsIso c.left := by
    refine isIso_of_local c hC fun U hU => ?_
    have e : (comap c).app (op U) = ((h U hU).isoIsPullback _ _ (H.app U)).hom := by
      apply (H.app U).hom_ext
      · rw [← NatTrans.comp_app, ← comap_comp, hr, IsPullback.isoIsPullback_hom_fst]
      · rw [← NatTrans.comp_app, ← comap_comp, hs, IsPullback.isoIsPullback_hom_snd]
    rw [e]
    infer_instance
  have : IsIso ((Over.forget S).map c) := ‹IsIso c.left›
  have : IsIso c := isIso_of_reflects_iso c (Over.forget S)
  let e : coord R ≅ coord P := ⟨comap (inv c), comap c, by simp [← comap_comp], by simp [← comap_comp]⟩
  unfold IsGluing at H ⊢
  refine H.of_iso e (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · simp [e, ← hr, ← comap_comp]
  · simp [e, ← hs, ← comap_comp]

end Langlands.AlgebraicGeometry.AffinePatching
