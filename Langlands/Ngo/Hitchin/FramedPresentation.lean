import Langlands.Ngo.Hitchin.FramedFibre
import Langlands.Ngo.Hitchin.CameralDisc

/-! # From a toral disc to the translated Cartesian presentations -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.AlgebraicGeometry
open Langlands.GroupScheme SemidirectProduct
open CategoryTheory.CartesianMonoidalCategory
open CommRingCat (ofHom)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin.FramedFibre

variable {B : Scheme.{u}} {X : Over B} {V : Over B} {T C R : Over X.left}
    {H : GroupScheme X.left} {σ : SchemeAction H T} {π : T ⟶ C}
    {W : Type v} [Group W] {Θ : Type w} [Group Θ] {φ : Θ →* MulAut W}
    {F : DeckSections R H φ} {a : Parameter X C V} {Y : Scheme.{u}} {q : Y ⟶ V.left}
    {ρ : W ⋊[φ] Θ →* Aut Y} {y : Y ⟶ (splittingCover X R V).left} {t : Y ⟶ T.left}

private lemma weyl_lift (h : Coordinates X σ π F a q ρ y t)
    {D Z : Over X.left} (r : D ⟶ R) (i : Z ⟶ D) (v : Z ⟶ T)
    (d : D.left ⟶ (splittingCover X R V).left)
    (hr : d ≫ pullback.fst R.hom (family X V).hom = r.left)
    (f : Z.left ⟶ Y) (hf : f ≫ y = i.left ≫ d) (ht : f ≫ t = v.left)
    (w : W) (l : Z.left ⟶ Z.left) (hl : l ≫ i.left = i.left)
    (hv : l ≫ v.left = (σ.act (i ≫ r ≫ F.coord w) v).left) :
    f ≫ (ρ (inl w)).asIso.hom = l ≫ f := by
  apply h.square.hom_ext
  · obtain ⟨b, hb, hb', hb''⟩ := h.weyl w
    have he : f ≫ b = (lift (i ≫ r ≫ F.coord w) v).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, hb, ← Category.assoc, hf, Category.assoc, ← Category.assoc d, hr]
        exact (congrArg (fun k => k.left) (lift_fst (i ≫ r ≫ F.coord w) v)).symm
      · rw [Category.assoc, hb', ht]
        exact (congrArg (fun k => k.left) (lift_snd (i ≫ r ≫ F.coord w) v)).symm
    rw [Category.assoc, hb'', ← Category.assoc, he, Category.assoc l, ht, hv]
    rfl
  · rw [Category.assoc, h.translate, ← Category.assoc, hf, Category.assoc l, hf,
      ← Category.assoc l, hl]
    change (i.left ≫ d) ≫ translation X F V 1 = _
    rw [translation_one, Category.comp_id]

private lemma translated_square (h : Coordinates X σ π F a q ρ y t)
    {D Z : Scheme.{u}} {d : D ⟶ (splittingCover X R V).left} {f : Z ⟶ Y} {i : Z ⟶ D}
    (s : IsPullback f i y d) (θ : Θ) :
    IsPullback (f ≫ (ρ (inr θ)⁻¹).asIso.hom) i y (d ≫ translation X F V θ⁻¹) := by
  rw [← map_inv]
  exact s.paste_horiz (IsPullback.of_horiz_isIso ⟨h.translate (inr θ⁻¹)⟩)

variable {Ω : Type u} [Field Ω] {b : Spec (.of Ω) ⟶ B}
    {ι : Type v} {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} {act : Θ →* P.Aut} {F : DeckSections R H (weylAction act)}
    {a : Parameter X C (Over.mk b)} {q : Y ⟶ Spec (.of Ω)}
    {ρ : P.weylGroup ⋊[weylAction act] Θ →* Aut Y}
    {y : Y ⟶ (splittingCover X R (Over.mk b)).left}

/-- A framed local toral model maps equivariantly into the split geometric
fibre. Translation of its frame gives a Cartesian square at every deck index. -/
theorem presentation (h : Coordinates X σ π F a q ρ y t)
    (u : Spec (.of (PowerSeries Ω)) ⟶ (family X (Over.mk b)).left)
    (hu : u ≫ projection X (Over.mk b) = Spec.map (ofHom PowerSeries.C))
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (hd : IsCameralDisc σ π F (u ≫ a.left) α) :
    let p := Spec.map (ofHom (algebraMap (PowerSeries Ω) (Local.cameralAlgebra α)))
    ∃ (d : Spec (.of (PowerSeries Ω)) ⟶ (splittingCover X R (Over.mk b)).left)
      (f : Spec (.of (Local.cameralAlgebra α)) ⟶ Y),
      d ≫ (splittingCover X R (Over.mk b)).hom = u ∧
      (∀ θ : Θ, IsPullback (f ≫ (ρ (inr θ)⁻¹).asIso.hom) p y
        (d ≫ translation X F (Over.mk b) θ⁻¹)) ∧
      (∀ w : P.weylGroup, f ≫ (ρ (inl w)).asIso.hom =
        Spec.map (ofHom (Local.cameralAction α w⁻¹).toRingHom) ≫ f) ∧
      f ≫ q = p ≫ Spec.map (ofHom PowerSeries.C) := by
  intro p
  obtain ⟨r, v, sv, hv⟩ := hd
  let i : Over.mk (p ≫ (u ≫ a.left) ≫ C.hom) ⟶ Over.mk ((u ≫ a.left) ≫ C.hom) :=
    Over.homMk p rfl
  let d := pullback.lift r.left u (show r.left ≫ R.hom = u ≫ (family X (Over.mk b)).hom by
    rw [Over.w r]
    change (u ≫ a.left) ≫ C.hom = _
    rw [Category.assoc, Over.w a])
  have hdu : d ≫ (splittingCover X R (Over.mk b)).hom = u := pullback.lift_snd ..
  have hw : v.left ≫ π.left = (p ≫ d) ≫ (splittingCover X R (Over.mk b)).hom ≫ a.left := by
    rw [Category.assoc p d, ← Category.assoc d, hdu]
    exact sv.w
  let f := h.square.lift v.left (p ≫ d) hw
  have hf : f ≫ y = p ≫ d := h.square.lift_snd ..
  have ht : f ≫ t = v.left := h.square.lift_fst ..
  have sq : IsPullback f p y d := by
    apply IsPullback.of_right _ hf h.square
    rw [ht, ← Category.assoc, hdu]
    exact sv
  refine ⟨d, f, hdu, translated_square h sq, fun w => ?_, ?_⟩
  · refine weyl_lift h r i v d (pullback.lift_fst ..) f hf ht w _ ?_ (hv w)
    change Spec.map _ ≫ p = p
    unfold p
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Local.cameralAction α w⁻¹).commutes))
  · rw [← h.over_base, ← Category.assoc, hf, Category.assoc, ← Category.assoc d, hdu, hu]

end Langlands.Ngo.Hitchin.FramedFibre
